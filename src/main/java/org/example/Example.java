package org.example;

import java.lang.classfile.ClassFile;
import java.lang.classfile.ClassModel;
import java.lang.classfile.CodeModel;
import java.lang.classfile.Instruction;
import java.lang.classfile.MethodModel;
import java.lang.classfile.Opcode;
import java.lang.classfile.Opcode.Kind;
import java.lang.classfile.constantpool.ClassEntry;
import java.lang.constant.ConstantDescs;
import java.lang.reflect.AccessFlag;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Optional;
import java.util.concurrent.atomic.LongAdder;
import java.util.jar.JarEntry;
import java.util.jar.JarFile;

public class Example {

    private static class Collector {

        public static record Stats(
            long maxDepth,
            float meanDepth,
            long assignments,
            long branches,
            long conditions,
            float meanOverrided,
            float meanFields,
            Map<String, ClassStat> classStats
        ) {
            public double ABC() {
                return Math.sqrt((double) (
                    Math.powExact(assignments, 2) +
                    Math.powExact(branches, 2) +
                    Math.powExact(conditions, 2)
                ));
            }

            public double ABCFor(String className) {
                var stat = classStats.get(className);
                return Math.sqrt((double) (
                    Math.powExact(stat.assignments.sum(), 2) +
                    Math.powExact(stat.branches.sum(), 2) +
                    Math.powExact(stat.conditions.sum(), 2)
                ));
            }

            public void printPlain() {
                System.out.printf("Depth: max=%d, mean=%.3f\n", maxDepth, meanDepth);
                System.out.printf("Assignments=%d, branches=%d, conditions=%d\n   ABC=%.3f\n", assignments, branches, conditions, ABC());
                System.out.printf("Mean overrided methods = %.3f\n", meanOverrided);
                System.out.printf("Mean fields = %.3f\n\n", meanFields);

                for (var entry : classStats.entrySet()) {
                    var stat = entry.getValue();
                    System.out.printf("%s\n", entry.getKey());
                    System.out.printf("   Depth = %d, overrided methods = %d, fields = %d\n", stat.depth, stat.overridedMethods, stat.fields);
                    System.out.printf("   Assignments=%d, branches=%d, conditions=%d\n   ABC=%.3f\n", 
                        stat.assignments.sum(), stat.branches.sum(), stat.conditions.sum(), ABCFor(entry.getKey()));
                }
            }

            public void printJson() {
                System.out.println("{");
                System.out.printf("  \"maxDepth\": %d,\n", maxDepth);
                System.out.printf("  \"meanDepth\": %.3f,\n", meanDepth);
                System.out.printf("  \"assignments\": %d,\n", assignments);
                System.out.printf("  \"branches\": %d,\n", branches);
                System.out.printf("  \"conditions\": %d,\n", conditions);
                System.out.printf("  \"ABC\": %.3f,\n", ABC());
                System.out.printf("  \"meanOverridedMethods\": %.3f,\n", meanOverrided);
                System.out.printf("  \"meanFields\": %.3f,\n", meanFields);

                System.out.println("  \"classes\": [");
                var entryIt = classStats.entrySet().iterator();
                while (entryIt.hasNext()) {
                    System.out.println("    {");
                    var entry = entryIt.next();
                    var stat = entry.getValue();
                    System.out.printf("      \"className\": \"%s\",\n", entry.getKey());
                    System.out.printf("      \"depth\": %s,\n", stat.depth);
                    System.out.printf("      \"overridedMethods\": %s,\n", stat.overridedMethods);
                    System.out.printf("      \"fields\": %s,\n", stat.fields);
                    System.out.printf("      \"assignments\": %d,\n", stat.assignments.sum());
                    System.out.printf("      \"branches\": %d,\n", stat.branches.sum());
                    System.out.printf("      \"conditions\": %d,\n", stat.conditions.sum());
                    System.out.printf("      \"ABC\": %.3f\n", ABCFor(entry.getKey()));
                    System.out.printf("    }%s\n", entryIt.hasNext() ? "," : "");
                }
                System.out.println("  ]");
                System.out.println("}");
            }
        }
    
        public static class ClassStat {
            LongAdder assignments = new LongAdder();
            LongAdder branches = new LongAdder();
            LongAdder conditions = new LongAdder();
            int depth = 0;
            int overridedMethods = 0;
            int fields = 0;
        }

        private Map<String, ClassModel> classModels = new HashMap<>();
        
        public Collector() { }

        public void add(ClassModel model) {
            this.classModels.put(model.thisClass().asInternalName(), model);
        }

        public Stats collectStats() {
            Map<String, ClassStat> stats = new HashMap<>();
            for (var model : this.classModels.values()) {
                var stat = new ClassStat();
                stat.fields = model.fields().size();
    
                var parent = model.superclass().map(p -> classModels.get(p.asInternalName()));
                while (parent.isPresent()) {
                    stat.depth++;
                    parent = parent.orElseThrow()
                        .superclass()
                        .map(p -> classModels.get(p.asInternalName()));
                }
                
                for (var method : model.methods()) {
                    method.code().ifPresent(codeModel -> processCode(codeModel, stat));

                    if (isConstructor(method) || isClassInit(method)) {
                        continue;
                    }
                    
                    var forbiddenMask = AccessFlag.BRIDGE.mask() | AccessFlag.SYNTHETIC.mask() | AccessFlag.PRIVATE.mask() | AccessFlag.STATIC.mask();
                    if ((method.flags().flagsMask() & forbiddenMask) != 0) {
                        continue;
                    }

                    if (parentsHaveSameMethod(method) || isInterfaceMethod(method, model.interfaces())) {
                        stat.overridedMethods++;
                    }
                }

                stats.put(model.thisClass().asInternalName(), stat);
            }

            long classes = 0;
            long maxDepth = 0;
            long sumDepth = 0;
            long assignments = 0;
            long branches = 0;
            long conditions = 0;
            long sumOverrided = 0;
            long sumFields = 0;
            for (var entry : stats.entrySet()) {
                var name = entry.getKey();
                var stat = entry.getValue();

                assignments += stat.assignments.sum();
                branches += stat.branches.sum();
                conditions += stat.conditions.sum();

                var model = classModels.get(name);
                if (model.flags().has(AccessFlag.INTERFACE)) {
                    continue;
                }
                classes++;

                maxDepth = Math.max(maxDepth, stat.depth);
                sumDepth += stat.depth;
                sumOverrided += stat.overridedMethods;
                sumFields += stat.fields;
            }

            float meanDepth = 0;
            float meanOverrided = 0;
            float meanFields = 0;
            if (classes != 0) {
                meanDepth = sumDepth * 1f / classes;
                meanOverrided = sumOverrided * 1f / classes;
                meanFields = sumFields * 1f / classes;
            }

            return new Stats(
                maxDepth, meanDepth, 
                assignments, branches, conditions,
                meanOverrided, 
                meanFields, 
                stats
            );
        }

        // https://docs.oracle.com/javase/specs/jvms/se25/html/jvms-2.html#jvms-2.9.1
        private static boolean isConstructor(MethodModel methodModel) {
            try {
                var parentClass = methodModel.parent().orElseThrow();
                if (parentClass.flags().has(AccessFlag.INTERFACE)) {
                    return false;
                }
            } catch (NoSuchElementException _) {
                return false;
            }

            if (!methodModel.methodName().equalsString(ConstantDescs.INIT_NAME)) {
                return false;
            }

            if (!methodModel.methodTypeSymbol().returnType().equals(ConstantDescs.CD_void)) {
                return false;
            }

            return true;
        }

        // https://docs.oracle.com/javase/specs/jvms/se25/html/jvms-2.html#jvms-2.9.2
        private static boolean isClassInit(MethodModel methodModel) {
            if (!methodModel.methodName().equalsString(ConstantDescs.CLASS_INIT_NAME)) {
                return false;
            }

            if (!methodModel.methodTypeSymbol().returnType().equals(ConstantDescs.CD_void)) {
                return false;
            }

            if (!methodModel.flags().has(AccessFlag.STATIC) || methodModel.methodTypeSymbol().parameterCount() > 0) {
                return false;
            }

            return true;
        }

        private boolean parentsHaveSameMethod(MethodModel methodModel) {
            Optional<ClassModel> parentOpt = methodModel.parent().flatMap(c -> c.superclass().map(p -> classModels.get(p.asInternalName()))); 
            while (parentOpt.isPresent()) {
                var parent = parentOpt.orElseThrow();
                if (isOverriden(methodModel, parent.methods())) {
                    return true;
                }

                if (isInterfaceMethod(methodModel, parent.interfaces())) {
                    return true;
                }

                parentOpt = parent.superclass().map(p -> classModels.get(p.asInternalName()));
            }

            return false;
        } 

        private boolean isInterfaceMethod(MethodModel methodModel, List<ClassEntry> interfaces) {
            for (var interfaze : interfaces) {
                var interfazeModel = classModels.get(interfaze.asInternalName());
                if (interfazeModel == null) {
                    continue;
                }

                if (isOverriden(methodModel, interfazeModel.methods())) {
                    return true;
                }

                if (isInterfaceMethod(methodModel, interfazeModel.interfaces())) {
                    return true;
                }
            }

            return false;
        }

        private boolean isOverriden(MethodModel methodModel, List<MethodModel> methods) {
            for (var method : methods) {
                if (method.flags().has(AccessFlag.PRIVATE) || method.flags().has(AccessFlag.STATIC)) {
                    continue;
                }

                if (methodModel.methodName().equals(method.methodName()) && methodModel.methodTypeSymbol().equals(method.methodTypeSymbol())) {
                    return true;
                }
            }

            return false;
        }

        private static void processCode(CodeModel codeModel, ClassStat stat) {
            codeModel.elementStream().parallel().forEach(el -> {
                Instruction instruction;
                if (el instanceof Instruction i) {
                    instruction = i;
                } else {
                    return;
                }

                var opcode = instruction.opcode();
                var opcodeKind = opcode.kind();
                if (opcodeKind == Kind.STORE) {
                    stat.assignments.increment();
                } else if (opcodeKind == Kind.INVOKE || opcodeKind == Kind.INVOKE_DYNAMIC) {
                    stat.branches.increment();
                } else if ((opcodeKind == Kind.BRANCH && opcode != Opcode.GOTO && opcode != Opcode.GOTO_W) || opcodeKind == Kind.LOOKUP_SWITCH || opcodeKind == Kind.TABLE_SWITCH) {
                    stat.conditions.increment();
                }
            });
        }
    }

    public static void main(String[] args) throws Exception {
        if (args.length < 1) {
            throw new Exception("Path to jar file isn't passed");
        }
        var jarPath = args[0];

        var collector = new Collector();
        try (JarFile sampleJar = new JarFile(jarPath)) {
            var jars = sampleJar.stream();
            var classFile = ClassFile.of();
            for (var jar : (Iterable<JarEntry>) jars::iterator) {
                var jarName = jar.getName(); 
                if (jarName.endsWith(".class") && !jarName.endsWith("module-info.class") && !jarName.endsWith("package-info.class")) {
                    var classModel = classFile.parse(sampleJar.getInputStream(jar).readAllBytes());
                    collector.add(classModel);
                }
            }
        } catch(Throwable t) {
            System.err.println(t);
        }

        var stats = collector.collectStats();
        var isJson = args.length > 1 && args[1].equals("--json");
        if (isJson) {
            stats.printJson();
        } else {
            stats.printPlain();
        }
    }
}
