package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3345: when a proof fails in a method containing a lambda literal, the prover must
 *  report the failure. It used to hang while building the counterexample (the solver was asked for the
 *  lambda's value and the reply was never read). Each test has a 120 s limit so a hang is a
 *  test failure, not a stuck suite. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3345 extends EscBase {

    @Test(timeout = 120000)
    public void testLambdaInAnyMatchFalseEnsuresIsReported() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    //@ ensures false;
                    static boolean f(java.util.Set<String> s) { return s.stream().anyMatch(x -> x.isEmpty()); }
                }
                """
                ,"/tt/A.java:4: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:3:) in method f",49
                ,"/tt/A.java:3: verify: Associated declaration: /tt/A.java:4:",9
                );
    }

    @Test(timeout = 120000)
    public void testCapturedLambdaFalseAssertIsReported() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    public static void m(String x) {
                        java.util.function.Predicate<String> p = s -> s.equals(x);
                        //@ assert false;
                    }
                }
                """
                ,"/tt/A.java:5: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    @Test(timeout = 120000)
    public void testNoLambdaFalseAssertIsReported() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    public static void m(String x) {
                        String p = x;
                        //@ assert false;
                    }
                }
                """
                ,"/tt/A.java:5: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }
}
