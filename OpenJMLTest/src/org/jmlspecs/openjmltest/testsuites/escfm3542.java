package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3542: a record whose compact constructor shares its generic component types is
 *  verified, not a crash of the prover. Each program is checked twice: a true postcondition on the
 *  accessor must prove, and a false postcondition on an unrelated method must be reported, so a
 *  verdict is a real one. The canonical-constructor tests are controls that behave the same
 *  whether or not the compact constructor is handled. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3542 extends EscBase {

    @Test(timeout = 120000)
    public void testCompactConstructorGenericComponentProves() {
        addOptions("--nonnull-by-default");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                public class A {
                    record R(List<String> xs) { R { } }
                    //@ ensures \\result == r.xs();
                    static List<String> get(R r) { return r.xs(); }
                }
                """
                );
    }

    @Test(timeout = 120000)
    public void testCompactConstructorGenericComponentFails() {
        addOptions("--nonnull-by-default");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                public class A {
                    record R(List<String> xs) { R { } }
                    //@ ensures \\result == r.xs();
                    static List<String> get(R r) { return r.xs(); }
                    //@ ensures false;
                    static int bad() {
                        return 0;
                    }
                }
                """
                ,"/tt/A.java:9: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:7:) in method bad",9
                ,"/tt/A.java:7: verify: Associated declaration: /tt/A.java:9:",9
                );
    }

    @Test(timeout = 120000)
    public void testCompactConstructorTwoGenericComponentsProves() {
        addOptions("--nonnull-by-default");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                public class A {
                    record R(List<String> xs, java.util.Map<String, Integer> m) { R { } }
                    //@ ensures \\result == r.xs();
                    static List<String> get(R r) { return r.xs(); }
                }
                """
                );
    }

    @Test(timeout = 120000)
    public void testCompactConstructorWithBodyStatementProves() {
        addOptions("--nonnull-by-default");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                public class A {
                    record R(List<String> xs) { R { xs = List.copyOf(xs); } }
                    //@ ensures \\result == r.xs();
                    static List<String> get(R r) { return r.xs(); }
                }
                """
                );
    }

    @Test(timeout = 120000)
    public void testCanonicalConstructorGenericComponentProves() {
        addOptions("--nonnull-by-default");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                public class A {
                    record R(List<String> xs) { R(List<String> xs) { this.xs = xs; } }
                    //@ ensures \\result == r.xs();
                    static List<String> get(R r) { return r.xs(); }
                }
                """
                );
    }

    @Test(timeout = 120000)
    public void testCanonicalConstructorGenericComponentFails() {
        addOptions("--nonnull-by-default");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                public class A {
                    record R(List<String> xs) { R(List<String> xs) { this.xs = xs; } }
                    //@ ensures \\result == r.xs();
                    static List<String> get(R r) { return r.xs(); }
                    //@ ensures false;
                    static int bad() {
                        return 0;
                    }
                }
                """
                ,"/tt/A.java:9: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:7:) in method bad",9
                ,"/tt/A.java:7: verify: Associated declaration: /tt/A.java:9:",9
                );
    }
}
