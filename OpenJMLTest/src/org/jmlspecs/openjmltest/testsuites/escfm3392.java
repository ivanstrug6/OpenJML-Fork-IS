package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3392: a record re-declares an interface's model method in a .jml file, and a class is
 *  first loaded from inside a contract clause (E.jml names G; G's specs are read while E is being
 *  entered). The prover used to end with an internal error (NullPointerException in the specification
 *  reader) and no verdict. The prover must give a verdict.
 *  The classes are read from a source path on disk (a class that is only a mock file is never loaded
 *  lazily, so the crash cannot be reached with mock files). */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3392 extends EscBase {

    static final String E_JAVA = """
            package p;

            final class E {
                String f(String x) {
                    return x + T.K;
                }
            }
            """;

    /** The only reference from E to G is inside this clause. */
    static final String E_JML = """
            package p;

            final class E {
                /*@ ensures \\result.equals(x + G.blank(x)); @*/
                //@ ensures false;
                String f(String x);
            }
            """;

    static final String G_JAVA = """
            package p;

            public final class G {
                public sealed interface R permits S, D {
                    String id();
                }

                public record S(String id, String path) implements R {
                }

                public record D(String id, String spec) implements R {
                }

                public static boolean blank(String s) {
                    return s.isBlank();
                }

                static R make(String id) {
                    return new S(id, id);
                }

                String use(S s) {
                    return s.path();
                }
            }
            """;

    /** The records re-declare the interface's model method ok(). */
    static final String G_JML = """
            package p;

            public final class G {
                public static sealed interface R permits S, D {
                    /*@ public model pure boolean ok(); @*/

                    /*@ spec_pure @*/ String id();
                }

                public static record S(String id, String path) implements R {
                    /*@ also public normal_behavior
                      @   ensures \\result <==> !blank(path);
                      @ public model pure boolean ok();
                      @*/
                }

                public static record D(String id, String spec) implements R {
                    /*@ also public normal_behavior
                      @   ensures \\result <==> !blank(spec);
                      @ public model pure boolean ok();
                      @*/
                }

                /*@ pure helper @*/ public static boolean blank(String s);

                /*@ ensures \\result.ok(); @*/
                static R make(String id);

                String use(S s);
            }
            """;

    static final String T_JAVA = """
            package p;

            public final class T {
                public static final String K = "k";

                static String reg(G g, G.R r) {
                    return r.id();
                }
            }
            """;

    static final String T_JML = """
            package p;

            public final class T {
                //@ ensures false;
                static String reg(G g, G.R r);
            }
            """;

    private static void write(String dir, String rel, String content) throws Exception {
        java.nio.file.Path p = java.nio.file.Paths.get(dir, rel);
        java.nio.file.Files.createDirectories(p.getParent());
        java.nio.file.Files.writeString(p, content);
    }

    /** Writes the five classes under dir/src and verifies the one named entry, reading the others from the source path. */
    private void helpOnDisk(String dir, String entry, Object... expectedResults) throws Exception {
        write(dir, "src/p/E.java", E_JAVA);
        write(dir, "src/p/E.jml", E_JML);
        write(dir, "src/p/G.java", G_JAVA);
        write(dir, "src/p/G.jml", G_JML);
        write(dir, "src/p/T.java", T_JAVA);
        if (entry.equals("T")) write(dir, "src/p/T.jml", T_JML);
        String src = dir + "/src";
        main.compile(new String[]{"--specs-path", src, "-sourcepath", src, "-cp", src, src + "/p/" + entry + ".java"}, mockFiles);
        outputCompare.compareResults(expectedResults, collector, true);
    }

    @Test(timeout = 120000)
    public void test3392NoInternalError() throws Exception {
        addOptions("--no-smt-strings");
        helpOnDisk("/tmp/escfm3392/crash", "E"
                ,anyorder(
                    seq("/tmp/escfm3392/crash/src/p/E.java:5: verify: The prover cannot establish an assertion (Postcondition: /tmp/escfm3392/crash/src/p/E.jml:4:) in method f",9
                       ,"/tmp/escfm3392/crash/src/p/E.jml:4: verify: Associated declaration: /tmp/escfm3392/crash/src/p/E.java:5:",9),
                    seq("/tmp/escfm3392/crash/src/p/E.java:5: verify: The prover cannot establish an assertion (Postcondition: /tmp/escfm3392/crash/src/p/E.jml:5:) in method f",9
                       ,"/tmp/escfm3392/crash/src/p/E.jml:5: verify: Associated declaration: /tmp/escfm3392/crash/src/p/E.java:5:",9))
                ,"/tmp/escfm3392/crash/src/p/G.java:19: verify: The prover cannot establish an assertion (Postcondition: /tmp/escfm3392/crash/src/p/G.jml:26:) in method make",9
                ,"/tmp/escfm3392/crash/src/p/G.jml:26: verify: Associated declaration: /tmp/escfm3392/crash/src/p/G.java:19:",9
                );
    }

    @Test(timeout = 120000)
    public void test3392Control() throws Exception {
        addOptions("--no-smt-strings");
        helpOnDisk("/tmp/escfm3392/control", "T"
                ,"/tmp/escfm3392/control/src/p/T.java:7: verify: The prover cannot establish an assertion (Postcondition: /tmp/escfm3392/control/src/p/T.jml:4:) in method reg",9
                ,"/tmp/escfm3392/control/src/p/T.jml:4: verify: Associated declaration: /tmp/escfm3392/control/src/p/T.java:7:",9
                ,"/tmp/escfm3392/control/src/p/G.java:19: verify: The prover cannot establish an assertion (Postcondition: /tmp/escfm3392/control/src/p/G.jml:26:) in method make",9
                ,"/tmp/escfm3392/control/src/p/G.jml:26: verify: Associated declaration: /tmp/escfm3392/control/src/p/G.java:19:",9
                );
    }
}
