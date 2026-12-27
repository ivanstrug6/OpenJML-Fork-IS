package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3225: a method reference on a call expression (make(g)::convert) passed to a callee
 *  whose contract calls a pure default method of the functional interface used to end the whole file
 *  with an internal error (IndexOutOfBoundsException) and no verdict. The prover must give a verdict. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3225 extends EscBase {

    @Test(timeout = 120000)
    public void test3225NoInternalError() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.Set;
                public class A {
                    public interface Conv {
                        String convert(String s);
                        /*@ pure @*/ default boolean reports() { return true; }
                    }
                    public static class Holder {
                        public String convert(String s) { return s; }
                    }
                    public static Holder make(String g) { return new Holder(); }

                    //@ requires terminals != null;
                    //@ ensures terminals.reports() ==> \\result != null;
                    private static /*@ nullable @*/ Set<String> pv(String roles, Conv terminals) {
                        return new java.util.HashSet<String>();
                    }

                    //@ ensures false;
                    public static java.util.Set<String> caller(String g) {
                        return pv(g, make(g)::convert);
                    }
                }
                """
                ,"/tt/A.java:21: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:19:) in method caller",9
                ,"/tt/A.java:19: verify: Associated declaration: /tt/A.java:21:",9
                ,"/tt/A.java:20: verify: The prover cannot establish an assertion (PossiblyNullReturn: /tt/A.java:20:) in method caller",32
                ,"/tt/A.java:20: verify: Associated declaration: /tt/A.java:20:",41
                ,"/tt/A.java:21: verify: Associated method exit",9
                );
    }

    @Test(timeout = 120000)
    public void test3225Control() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    public interface Conv {
                        String convert(String s);
                        /*@ pure @*/ default boolean reports() { return true; }
                    }
                    public static class Holder {
                        public String convert(String s) { return s; }
                    }
                    public static Holder make(String g) { return new Holder(); }

                    //@ requires terminals != null;
                    //@ ensures \\result != null;
                    private static java.util.Set<String> pv(String roles, Conv terminals) {
                        return new java.util.HashSet<String>();
                    }

                    //@ ensures \\result == null;
                    public static java.util.Set<String> caller(String g) {
                        return pv(g, make(g)::convert);
                    }
                }
                """
                ,"/tt/A.java:20: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:18:) in method caller",9
                ,"/tt/A.java:18: verify: Associated declaration: /tt/A.java:20:",9
                );
    }
}
