package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3435: inside a method's own specification, \old(e), \pre(e) and \past(e) are evaluated in
 *  that method's pre-state. A pure method used inside another method's JML is described by facts stated at
 *  that call, so its \old reads the state at the call, not the entry of the method being verified. Each test
 *  pairs a true claim with a false twin or a contradiction control; the last three tests are controls that
 *  already hold (Java call sites, an unchanged field, a call inside the caller's labelled \old). */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3435 extends EscBase {

    /** f is 1 at entry and 5 at the JML call: next() is 6 (callState proves) and not 2 (entryState is reported). */
    @Test(timeout = 120000)
    public void testJmlCallReadsOldAtTheCall() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    /*@ public normal_behavior
                      @   requires f < 1000;
                      @   ensures \\result == \\old(f) + 1;
                      @ pure
                      @*/
                    public int next() {
                        return f + 1;
                    }

                    //@ requires f == 1;
                    public void callState() {
                        f = 5;
                        //@ assert next() == 6;
                    }

                    //@ requires f == 1;
                    public void entryState() {
                        f = 5;
                        //@ assert next() == 2;
                    }
                }
                """
                ,"/tt/A.java:24: verify: The prover cannot establish an assertion (Assert) in method entryState",13
                );
    }

    /** Contradiction control: after the true claim about the JML call, assert false is reported. */
    @Test(timeout = 120000)
    public void testJmlCallLeavesConsistentFacts() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    /*@ public normal_behavior
                      @   requires f < 1000;
                      @   ensures \\result == \\old(f) + 1;
                      @ pure
                      @*/
                    public int next() {
                        return f + 1;
                    }

                    //@ requires f == 1;
                    public void thenFalse() {
                        f = 5;
                        //@ assert next() == 6;
                        //@ assert false;
                    }
                }
                """
                ,"/tt/A.java:19: verify: The prover cannot establish an assertion (Assert) in method thenFalse",13
                );
    }

    /** Inside a quantifier body: next() is 6 (callState proves) and not 2 (entryState is reported). */
    @Test(timeout = 120000)
    public void testQuantifiedJmlCallReadsOldAtTheCall() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    /*@ public normal_behavior
                      @   requires f < 1000;
                      @   ensures \\result == \\old(f) + 1;
                      @ pure
                      @*/
                    public int next() {
                        return f + 1;
                    }

                    //@ requires f == 1;
                    public void callState() {
                        f = 5;
                        //@ assert (\\forall int i; 0 <= i && i < 1; next() == 6);
                    }

                    //@ requires f == 1;
                    public void entryState() {
                        f = 5;
                        //@ assert (\\forall int i; 0 <= i && i < 1; next() == 2);
                    }
                }
                """
                ,"/tt/A.java:18: warning: No term in this quantified expression can serve as an SMT trigger for i: it is used only in arithmetic, comparisons or logical operations, so the solver may not use the quantifier, or may instantiate it without end; consider stating the property with a model function or pure method",21
                ,"/tt/A.java:24: warning: No term in this quantified expression can serve as an SMT trigger for i: it is used only in arithmetic, comparisons or logical operations, so the solver may not use the quantifier, or may instantiate it without end; consider stating the property with a model function or pure method",21
                ,"/tt/A.java:24: verify: The prover cannot establish an assertion (Assert) in method entryState",13
                );
    }

    /** set(v) ensures next() == v + 1; the caller sets f to 3 and calls set(5): f == 5 after it (thenTrue proves) and the facts are consistent (assert false in thenFalse is reported). */
    @Test(timeout = 120000)
    public void testJmlCallInsideAJavaCallsSpec() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    /*@ public normal_behavior
                      @   requires f < 1000;
                      @   ensures \\result == \\old(f) + 1;
                      @ pure
                      @*/
                    public int next() {
                        return f + 1;
                    }

                    /*@ public normal_behavior
                      @   requires v < 1000;
                      @   assignable f;
                      @   ensures f == v;
                      @   ensures next() == v + 1;
                      @*/
                    public void set(int v) {
                        f = v;
                    }

                    //@ requires f == 1;
                    public void thenFalse() {
                        f = 3;
                        set(5);
                        //@ assert false;
                    }

                    //@ requires f == 1;
                    public void thenTrue() {
                        f = 3;
                        set(5);
                        //@ assert f == 5;
                    }
                }
                """
                ,"/tt/A.java:29: verify: The prover cannot establish an assertion (Assert) in method thenFalse",13
                );
    }

    /** next() ensures \result == \pre(f) + 1; f is 1 at entry and 5 at the JML call: next() is 6 (callState proves) and not 2 (entryState is reported). */
    @Test(timeout = 120000)
    public void testPreInJmlCallReadsTheCall() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    /*@ public normal_behavior
                      @   requires f < 1000;
                      @   ensures \\result == \\pre(f) + 1;
                      @ pure
                      @*/
                    public int next() {
                        return f + 1;
                    }

                    //@ requires f == 1;
                    public void callState() {
                        f = 5;
                        //@ assert next() == 6;
                    }

                    //@ requires f == 1;
                    public void entryState() {
                        f = 5;
                        //@ assert next() == 2;
                    }
                }
                """
                ,"/tt/A.java:24: verify: The prover cannot establish an assertion (Assert) in method entryState",13
                );
    }

    /** next() ensures \result == \past(f) + 1; f is 1 at entry and 5 at the JML call: next() is 6 (callState proves) and not 2 (entryState is reported). */
    @Test(timeout = 120000)
    public void testPastInJmlCallReadsTheCall() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    /*@ public normal_behavior
                      @   requires f < 1000;
                      @   ensures \\result == \\past(f) + 1;
                      @ pure
                      @*/
                    public int next() {
                        return f + 1;
                    }

                    //@ requires f == 1;
                    public void callState() {
                        f = 5;
                        //@ assert next() == 6;
                    }

                    //@ requires f == 1;
                    public void entryState() {
                        f = 5;
                        //@ assert next() == 2;
                    }
                }
                """
                ,"/tt/A.java:24: verify: The prover cannot establish an assertion (Assert) in method entryState",13
                );
    }

    /** Control: next() called from Java code after f changed to 5 returns 6 (callState proves), not 2 (entryState is reported). */
    @Test(timeout = 120000)
    public void testJavaCallSiteControl() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    /*@ public normal_behavior
                      @   requires f < 1000;
                      @   ensures \\result == \\old(f) + 1;
                      @ pure
                      @*/
                    public int next() {
                        return f + 1;
                    }

                    //@ requires f == 1;
                    public void callState() {
                        f = 5;
                        int r = next();
                        //@ assert r == 6;
                    }

                    //@ requires f == 1;
                    public void entryState() {
                        f = 5;
                        int r = next();
                        //@ assert r == 2;
                    }
                }
                """
                ,"/tt/A.java:26: verify: The prover cannot establish an assertion (Assert) in method entryState",13
                );
    }

    /** Control: with f unchanged (1), the JML call next() is 2 (two proves), not 6 (six is reported). */
    @Test(timeout = 120000)
    public void testUnchangedFieldControl() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    /*@ public normal_behavior
                      @   requires f < 1000;
                      @   ensures \\result == \\old(f) + 1;
                      @ pure
                      @*/
                    public int next() {
                        return f + 1;
                    }

                    //@ requires f == 1;
                    public void six() {
                        //@ assert next() == 6;
                    }

                    //@ requires f == 1;
                    public void two() {
                        //@ assert next() == 2;
                    }
                }
                """
                ,"/tt/A.java:17: verify: The prover cannot establish an assertion (Assert) in method six",13
                );
    }

    /** Control: next() without \old in its spec, called inside \old(..., L) of the caller, where f is 5 at L, 7 after it and 1 at entry: the value is 6 (at6 proves), not 2 or 8, and the facts are consistent. */
    @Test(timeout = 120000)
    public void testCallAtLabelPlainControl() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    /*@ public normal_behavior
                      @   requires f < 1000;
                      @   ensures \\result == f + 1;
                      @ pure
                      @*/
                    public int next() {
                        return f + 1;
                    }

                    //@ requires f == 1;
                    public void at2() {
                        f = 5;
                        L: f = 7;
                        //@ assert \\old(next(), L) == 2;
                    }

                    //@ requires f == 1;
                    public void at6() {
                        f = 5;
                        L: f = 7;
                        //@ assert \\old(next(), L) == 6;
                    }

                    //@ requires f == 1;
                    public void at6ThenFalse() {
                        f = 5;
                        L: f = 7;
                        //@ assert \\old(next(), L) == 6;
                        //@ assert false;
                    }

                    //@ requires f == 1;
                    public void at8() {
                        f = 5;
                        L: f = 7;
                        //@ assert \\old(next(), L) == 8;
                    }
                }
                """
                ,"/tt/A.java:19: verify: The prover cannot establish an assertion (Assert) in method at2",13
                ,"/tt/A.java:34: verify: The prover cannot establish an assertion (Assert) in method at6ThenFalse",13
                ,"/tt/A.java:41: verify: The prover cannot establish an assertion (Assert) in method at8",13
                );
    }
}
