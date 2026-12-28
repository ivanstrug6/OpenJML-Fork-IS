package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3419: a postcondition is checked against the state on every path that reaches the method's
 *  exit, including paths that join after a switch (statement, expression or fall-through), a nested if, or a
 *  return inside try/finally. In every case get() is a pure method with ensures \result == f. A false
 *  program is reported; its true twin proves; a path twin (ensures <path condition> ==> false) is reported,
 *  which shows the path is reachable. A break or continue out of a try/finally is checked, with the finally block run before the jump. A test marked
 *  RED-expected fails on the unfixed prover. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3419 extends EscBase {

    /** RED-expected: after the switch get() is 1 when k == 0, so it differs from its old value 0. */
    @Test(timeout = 120000)
    public void testSwitchBreakOldFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures get() == \\old(get());
                    public void sw(int k) {
                        switch (k) { case 0: f = 1; break; default: break; }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method sw",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** RED-expected: after the switch get() is 1 when k == 0. */
    @Test(timeout = 120000)
    public void testSwitchBreakFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures get() == 0;
                    public void swNoOld(int k) {
                        switch (k) { case 0: f = 1; break; default: break; }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method swNoOld",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** Twin of swNoOld: the true value on both paths; proves. */
    @Test(timeout = 120000)
    public void testSwitchBreakTwinProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures get() == (k == 0 ? 1 : 0);
                    public void swTwin(int k) {
                        switch (k) { case 0: f = 1; break; default: break; }
                    }
                }
                """
                );
    }

    /** RED-expected: the k == 0 path of swNoOld is reachable, so k == 0 ==> false must be reported. */
    @Test(timeout = 120000)
    public void testSwitchBreakPathFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures k == 0 ==> false;
                    public void swPath(int k) {
                        switch (k) { case 0: f = 1; break; default: break; }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method swPath",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** RED-expected: after the switch expression get() is 1 when k == 0. */
    @Test(timeout = 120000)
    public void testSwitchYieldFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures get() == 0;
                    public void swYield(int k) {
                        int r = switch (k) {
                            case 0: f = 1; yield 1;
                            default: yield 0;
                        };
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method swYield",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** Twin of swYield: the true value on both paths; proves. */
    @Test(timeout = 120000)
    public void testSwitchYieldTwinProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures get() == (k == 0 ? 1 : 0);
                    public void swYieldTwin(int k) {
                        int r = switch (k) {
                            case 0: f = 1; yield 1;
                            default: yield 0;
                        };
                    }
                }
                """
                );
    }

    /** RED-expected: the k == 0 path of swYield is reachable, so k == 0 ==> false must be reported. */
    @Test(timeout = 120000)
    public void testSwitchYieldPathFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures k == 0 ==> false;
                    public void swYieldPath(int k) {
                        int r = switch (k) {
                            case 0: f = 1; yield 1;
                            default: yield 0;
                        };
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method swYieldPath",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** RED-expected: case 0 writes and falls into case 1; get() is 1 when k == 0. */
    @Test(timeout = 120000)
    public void testSwitchFallThroughFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures get() == 0;
                    public void swFall(int k) {
                        switch (k) { case 0: f = 1; case 1: break; default: break; }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method swFall",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** Twin of swFall: the true value on both paths; proves. */
    @Test(timeout = 120000)
    public void testSwitchFallThroughTwinProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures get() == (k == 0 ? 1 : 0);
                    public void swFallTwin(int k) {
                        switch (k) { case 0: f = 1; case 1: break; default: break; }
                    }
                }
                """
                );
    }

    /** RED-expected: the k == 0 path of swFall is reachable, so k == 0 ==> false must be reported. */
    @Test(timeout = 120000)
    public void testSwitchFallThroughPathFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures k == 0 ==> false;
                    public void swFallPath(int k) {
                        switch (k) { case 0: f = 1; case 1: break; default: break; }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method swFallPath",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** RED-expected: calls before, inside and after the switch; the k == 0 path is reachable, so k == 0 ==> false must be reported. */
    @Test(timeout = 120000)
    public void testSwitchCallsPathFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures k == 0 ==> false;
                    public void swNullGuard(int k) {
                        int u = get();
                        switch (k) { case 0: f = 1; u = get(); break; default: break; }
                        int t = get();
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method swNullGuard",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** Twin of swNullGuard: when k != 0 nothing is written, so the calls before and after agree; proves. */
    @Test(timeout = 120000)
    public void testSwitchCallsTwinProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    public void swNullGuardTwin(int k) {
                        int u = get();
                        switch (k) { case 0: f = 1; u = get(); break; default: break; }
                        int t = get();
                        //@ assert k != 0 ==> t == u;
                    }
                }
                """
                );
    }

    /** Control: swNullGuard with an if in place of the switch; the k == 0 path is reachable and is reported. */
    @Test(timeout = 120000)
    public void testIfCallsPathFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures k == 0 ==> false;
                    public void ifNullGuardCtl(int k) {
                        int u = get();
                        if (k == 0) { f = 1; u = get(); }
                        int t = get();
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method ifNullGuardCtl",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** RED-expected: the old value of get() is 0, not 12345, on the a && c path. */
    @Test(timeout = 120000)
    public void testNestedIfOldFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures a && c ==> \\old(get()) == 12345;
                    public void nested(boolean a, boolean c) {
                        if (a) { if (c) { f = 1; } int t = get(); }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method nested",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** Twin of nested: the old value of get() is 0; proves. */
    @Test(timeout = 120000)
    public void testNestedIfOldTwinProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures a && c ==> \\old(get()) == 0;
                    public void nestedTwin(boolean a, boolean c) {
                        if (a) { if (c) { f = 1; } int t = get(); }
                    }
                }
                """
                );
    }

    /** RED-expected: the a && c path of nested is reachable, so a && c ==> false must be reported. */
    @Test(timeout = 120000)
    public void testNestedIfPathFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures a && c ==> false;
                    public void nestedPath(boolean a, boolean c) {
                        if (a) { if (c) { f = 1; } int t = get(); }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method nestedPath",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** Control: a single if writes f; get() differs from its old value when k == 0 and is reported. */
    @Test(timeout = 120000)
    public void testIfOldFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures get() == \\old(get());
                    public void ifOld(int k) {
                        if (k == 0) { f = 1; }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method ifOld",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** Control: straight-line write then call; the old value of get() is 0, not 12345, and is reported. */
    @Test(timeout = 120000)
    public void testStraightOldFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures \\old(get()) == 12345;
                    public void straight() {
                        f = 1;
                        int t = get();
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method straight",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** RED-expected: when b the finally sets f = 2 after the return, so f == 1 is false at exit. */
    @Test(timeout = 120000)
    public void testTryFinallyReturnFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ assignable f;
                    //@ ensures f == 1;
                    public void tfField(boolean b) {
                        if (b) {
                            try { f = 1; return; } finally { f = 2; }
                        }
                        f = 1;
                    }
                }
                """
                ,"/tt/A.java:15: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:12:) in method tfField",26
                ,"/tt/A.java:12: verify: Associated declaration: /tt/A.java:15:",9
                );
    }

    /** RED-expected: the b path of tfField is reachable, so b ==> false must be reported. */
    @Test(timeout = 120000)
    public void testTryFinallyReturnPathFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ assignable f;
                    //@ ensures b ==> false;
                    public void tfFieldPath(boolean b) {
                        if (b) {
                            try { f = 1; return; } finally { f = 2; }
                        }
                        f = 1;
                    }
                }
                """
                ,"/tt/A.java:15: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:12:) in method tfFieldPath",26
                ,"/tt/A.java:12: verify: Associated declaration: /tt/A.java:15:",9
                );
    }

    /** RED-expected: as tfField with b required; f is 2 at exit. */
    @Test(timeout = 120000)
    public void testTryFinallyReturnRequiredFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires b;
                    //@ assignable f;
                    //@ ensures f == 1;
                    public void tfA(boolean b) {
                        if (b) {
                            try { f = 1; return; } finally { f = 2; }
                        }
                        f = 1;
                    }
                }
                """
                ,"/tt/A.java:16: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method tfA",26
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:16:",9
                );
    }

    /** RED-expected: under requires b the b path of tfA is reachable, so b ==> false must be reported. */
    @Test(timeout = 120000)
    public void testTryFinallyReturnRequiredPathFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires b;
                    //@ assignable f;
                    //@ ensures b ==> false;
                    public void tfAPath(boolean b) {
                        if (b) {
                            try { f = 1; return; } finally { f = 2; }
                        }
                        f = 1;
                    }
                }
                """
                ,"/tt/A.java:16: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method tfAPath",26
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:16:",9
                );
    }

    /** Twin of tfA: f is 2 at exit; proves. */
    @Test(timeout = 120000)
    public void testTryFinallyReturnRequiredTwinProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires b;
                    //@ assignable f;
                    //@ ensures f == 2;
                    public void tfB(boolean b) {
                        if (b) {
                            try { f = 1; return; } finally { f = 2; }
                        }
                        f = 1;
                    }
                }
                """
                );
    }

    /** Twin of tfField: f is 2 on both exits; proves. */
    @Test(timeout = 120000)
    public void testTryFinallyReturnTwinProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ assignable f;
                    //@ ensures get() == 2;
                    public void tfTwoTrue(boolean b) {
                        if (b) {
                            try { f = 1; return; } finally { f = 2; }
                        }
                        f = 2;
                    }
                }
                """
                );
    }

    /** Control: the non-void form of tfField; f is 2 at exit when b and is reported. */
    @Test(timeout = 120000)
    public void testTryFinallyReturnIntFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ assignable f;
                    //@ ensures f == 1;
                    public int tfInt(boolean b) {
                        if (b) {
                            try { f = 1; return 1; } finally { f = 2; }
                        }
                        f = 1;
                        return 0;
                    }
                }
                """
                ,"/tt/A.java:15: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:12:) in method tfInt",26
                ,"/tt/A.java:12: verify: Associated declaration: /tt/A.java:15:",9
                );
    }

    /** A break that leaves a try/finally runs the finally block first, so f is 2 on exit when b is true and ensures f == 1 fails. */
    @Test(timeout = 120000)
    public void testBreakOutOfFinallyFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures f == 1;
                    public void breakFinally(boolean b) {
                        //@ loop_writes f;
                        while (true) {
                            if (b) { try { f = 1; break; } finally { f = 2; } }
                            f = 1;
                            break;
                        }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method breakFinally",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** Twin of testBreakOutOfFinallyFails: the postcondition that matches the finally-then-break order proves. */
    @Test(timeout = 120000)
    public void testBreakOutOfFinallyProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures b ? f == 2 : f == 1;
                    public void breakFinally(boolean b) {
                        //@ loop_writes f;
                        while (true) {
                            if (b) { try { f = 1; break; } finally { f = 2; } }
                            f = 1;
                            break;
                        }
                    }
                }
                """
                );
    }

    /** Twin of testBreakOutOfFinallyFails: ensures b ==> false is reported, which shows the break path is reachable. */
    @Test(timeout = 120000)
    public void testBreakOutOfFinallyPathReachable() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures b ==> false;
                    public void breakFinally(boolean b) {
                        //@ loop_writes f;
                        while (true) {
                            if (b) { try { f = 1; break; } finally { f = 2; } }
                            f = 1;
                            break;
                        }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method breakFinally",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** A continue that leaves a try/finally runs the finally block first, so f is 2 after the loop when b is true and ensures f == 1 fails. */
    @Test(timeout = 120000)
    public void testContinueOutOfFinallyFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures f == 1;
                    public void continueFinally(boolean b) {
                        int i = 0;
                        //@ loop_invariant 0 <= i && i <= 1;
                        //@ loop_invariant i == 1 ==> f == (b ? 2 : 1);
                        //@ loop_writes f, i;
                        //@ decreases 1 - i;
                        while (i < 1) {
                            i++;
                            if (b) { try { f = 1; continue; } finally { f = 2; } }
                            f = 1;
                        }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method continueFinally",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** Twin of testContinueOutOfFinallyFails: the postcondition that matches the finally-then-continue order proves. */
    @Test(timeout = 120000)
    public void testContinueOutOfFinallyProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures b ? f == 2 : f == 1;
                    public void continueFinally(boolean b) {
                        int i = 0;
                        //@ loop_invariant 0 <= i && i <= 1;
                        //@ loop_invariant i == 1 ==> f == (b ? 2 : 1);
                        //@ loop_writes f, i;
                        //@ decreases 1 - i;
                        while (i < 1) {
                            i++;
                            if (b) { try { f = 1; continue; } finally { f = 2; } }
                            f = 1;
                        }
                    }
                }
                """
                );
    }

    /** Control: the loop breaks after f = 1 when n > 0; get() == 0 is false and is reported. */
    @Test(timeout = 120000)
    public void testLoopBreakFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures get() == 0;
                    public void loopBreak(int n) {
                        //@ loop_writes f;
                        while (n > 0) { f = 1; break; }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method loopBreak",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** Control: the loop writes f = 1 then continues when n > 0; get() == 0 is false and is reported. */
    @Test(timeout = 120000)
    public void testLoopContinueFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0 && n >= 0;
                    //@ assignable f;
                    //@ ensures get() == 0;
                    public void loopContinue(int n) {
                        int i = 0;
                        //@ loop_invariant 0 <= i && i <= n;
                        //@ loop_writes f, i;
                        //@ decreases n - i;
                        while (i < n) { i++; if (i == 1) { f = 1; continue; } }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method loopContinue",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }

    /** Control: a labeled break leaves the block after f = 1 when b; get() == 0 is false and is reported. */
    @Test(timeout = 120000)
    public void testLabeledBreakFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    //@ public normal_behavior
                    //@   ensures \\result == f;
                    //@ pure
                    public int get() { return f; }

                    //@ requires f == 0;
                    //@ assignable f;
                    //@ ensures get() == 0;
                    public void labeledBreak(boolean b) {
                        out: { if (b) { f = 1; break out; } }
                    }
                }
                """
                ,"/tt/A.java:14: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:13:) in method labeledBreak",17
                ,"/tt/A.java:13: verify: Associated declaration: /tt/A.java:14:",9
                );
    }
}
