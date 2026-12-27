package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3324 case A8: a caller that declares assignable b.* must be allowed to call a callee
 *  that declares assignable b.* on the same object. The twin (callee assignable b.f) proves today; the
 *  control (callee assignable c.*, caller b.*) must be reported. A test marked RED-expected fails on the
 *  unfixed prover. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3324a extends EscBase {

    /** RED-expected: caller assignable b.*, callee assignable b.* on the same object. */
    @Test(timeout = 120000)
    public void testA8Proves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                final class Box { int f; }
                final class A {
                    /*@ private normal_behavior assignable b.*; @*/
                    private static void cStar(Box b) { //@ assume false;
                    }
                    /*@ private normal_behavior assignable b.*; @*/
                    private static void a8(Box b) { cStar(b); }
                }
                """
                );
    }

    /** Twin of a8: callee assignable b.f; proves. */
    @Test(timeout = 120000)
    public void testStarFProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                final class Box { int f; }
                final class A {
                    /*@ private normal_behavior assignable b.f; @*/
                    private static void cF(Box b) { //@ assume false;
                    }
                    /*@ private normal_behavior assignable b.*; @*/
                    private static void starF(Box b) { cF(b); }
                }
                """
                );
    }

    /** Control: callee writes c.*, caller declares only b.*; must be reported. */
    @Test(timeout = 120000)
    public void testCtlOtherFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                final class Box { int f; }
                final class A {
                    /*@ private normal_behavior assignable b.*; @*/
                    private static void cStar(Box b) { //@ assume false;
                    }
                    /*@ private normal_behavior assignable b.*; @*/
                    private static void ctlOther(Box b, Box c) { cStar(c); }
                }
                """
                ,"/tt/A.java:8: verify: The prover cannot establish an assertion (Assignable: /tt/A.java:7:) in method ctlOther: b.*",55
                ,"/tt/A.java:7: verify: Associated declaration: /tt/A.java:8:",33
                );
    }
}
