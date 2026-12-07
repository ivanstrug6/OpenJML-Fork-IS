package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3438: a guarded no-change assumption relates a pure method's value after a heap change to its
 *  value before it, under a guard that reads values the change defines (the callee's precondition, its
 *  receiver, the allocated object). It must be stated where those values are defined, so the proof script is
 *  well formed and each method gets its verdict. In the first three tests the pure method is used for the
 *  first time in a loop's head state after the loop, once the loop body has used it after such a change; each
 *  pairs a true claim with its false twin. The last two tests are controls with the same loop and claims. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3438 extends EscBase {

    /** inc() ensures get() == \old(v) + 1, so the loop body uses get() after the call; after the loop get() is used in the loop-head state for the first time: get() == v there (same proves), not v + 1 (plusOne is reported). */
    @Test(timeout = 120000)
    public void testCallInLoopThenPureAfterLoop() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                class Box {
                    public int v;

                    /*@ public normal_behavior
                      @   ensures \\result == v;
                      @ pure @*/
                    public int get() { return v; }

                    /*@ public normal_behavior
                      @   requires v < 100;
                      @   assignable v;
                      @   ensures get() == \\old(v) + 1;
                      @*/
                    public void inc() { v++; }
                }

                public class A {
                    static void plusOne(Box b, int n) {
                        int i = 0;
                        //@ loop_writes i, b.v;
                        while (i < n && b.v < 50) {
                            b.inc();
                            i++;
                        }
                        //@ assert b.get() == b.v + 1;
                    }

                    static void same(Box b, int n) {
                        int i = 0;
                        //@ loop_writes i, b.v;
                        while (i < n && b.v < 50) {
                            b.inc();
                            i++;
                        }
                        //@ assert b.get() == b.v;
                    }
                }
                """
                ,"/tt/A.java:27: verify: The prover cannot establish an assertion (Assert) in method plusOne",13
                );
    }

    /** A constructor with a precondition allocates in the loop body, which then uses get(); after the loop get() is used in the loop-head state for the first time: get() == v there (same proves), not v + 1 (plusOne is reported). */
    @Test(timeout = 120000)
    public void testAllocationInLoopThenPureAfterLoop() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                final class Cell {
                    int v;

                    /*@ normal_behavior
                      @   requires x >= 0;
                      @   ensures v == x;
                      @ pure @*/
                    Cell(int x) { v = x; }
                }

                class Box {
                    public int v;

                    /*@ public normal_behavior
                      @   ensures \\result == v;
                      @ pure @*/
                    public int get() { return v; }
                }

                public class A {
                    static void plusOne(Box b, int n) {
                        int i = 0;
                        //@ maintaining 0 <= i;
                        //@ loop_writes i;
                        while (i < n) {
                            Cell k = new Cell(i);
                            //@ assert b.get() == b.v;
                            i++;
                        }
                        //@ assert b.get() == b.v + 1;
                    }

                    static void same(Box b, int n) {
                        int i = 0;
                        //@ maintaining 0 <= i;
                        //@ loop_writes i;
                        while (i < n) {
                            Cell k = new Cell(i);
                            //@ assert b.get() == b.v;
                            i++;
                        }
                        //@ assert b.get() == b.v;
                    }
                }
                """
                ,"/tt/A.java:32: verify: The prover cannot establish an assertion (Assert) in method plusOne",13
                );
    }

    /** As the first test, with a loop invariant b.v == i: after the loop get() is n (reachesN proves), not n + 1 (reachesNPlusOne is reported). */
    @Test(timeout = 120000)
    public void testCallInLoopWithInvariantThenPureAfterLoop() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                class Box {
                    public int v;

                    /*@ public normal_behavior
                      @   ensures \\result == v;
                      @ pure @*/
                    public int get() { return v; }

                    /*@ public normal_behavior
                      @   requires v < 100;
                      @   assignable v;
                      @   ensures get() == \\old(v) + 1;
                      @*/
                    public void inc() { v++; }
                }

                public class A {
                    //@ requires 0 <= n && n < 50 && b.v == 0;
                    static void reachesN(Box b, int n) {
                        int i = 0;
                        //@ maintaining 0 <= i && i <= n && b.v == i;
                        //@ loop_writes i, b.v;
                        //@ decreases n - i;
                        while (i < n) {
                            b.inc();
                            i++;
                        }
                        //@ assert b.get() == n;
                    }

                    //@ requires 0 <= n && n < 50 && b.v == 0;
                    static void reachesNPlusOne(Box b, int n) {
                        int i = 0;
                        //@ maintaining 0 <= i && i <= n && b.v == i;
                        //@ loop_writes i, b.v;
                        //@ decreases n - i;
                        while (i < n) {
                            b.inc();
                            i++;
                        }
                        //@ assert b.get() == n + 1;
                    }
                }
                """
                ,"/tt/A.java:43: verify: The prover cannot establish an assertion (Assert) in method reachesNPlusOne",13
                );
    }

    /** Control: the loop condition uses get() in the loop-head state before the body changes the heap, so its facts and the no-change assumption are stated after the values they read: get() == v after the loop (same proves), not v + 1 (plusOne is reported). */
    @Test(timeout = 120000)
    public void testPureInLoopConditionControl() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                class Box {
                    public int v;

                    /*@ public normal_behavior
                      @   ensures \\result == v;
                      @ pure @*/
                    public int get() { return v; }

                    /*@ public normal_behavior
                      @   requires v < 100;
                      @   assignable v;
                      @   ensures get() == \\old(v) + 1;
                      @*/
                    public void inc() { v++; }
                }

                public class A {
                    static void plusOne(Box b, int n) {
                        int i = 0;
                        //@ loop_writes i, b.v;
                        while (i < n && b.get() < 50) {
                            b.inc();
                            i++;
                        }
                        //@ assert b.get() == b.v + 1;
                    }

                    static void same(Box b, int n) {
                        int i = 0;
                        //@ loop_writes i, b.v;
                        while (i < n && b.get() < 50) {
                            b.inc();
                            i++;
                        }
                        //@ assert b.get() == b.v;
                    }
                }
                """
                ,"/tt/A.java:27: verify: The prover cannot establish an assertion (Assert) in method plusOne",13
                );
    }

    /** Control: inc() ensures v == \old(v) + 1, so the loop body does not use get(); after the loop get() == v (same proves), not v + 1 (plusOne is reported). */
    @Test(timeout = 120000)
    public void testNoPureInCalleeSpecControl() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                class Box {
                    public int v;

                    /*@ public normal_behavior
                      @   ensures \\result == v;
                      @ pure @*/
                    public int get() { return v; }

                    /*@ public normal_behavior
                      @   requires v < 100;
                      @   assignable v;
                      @   ensures v == \\old(v) + 1;
                      @*/
                    public void inc() { v++; }
                }

                public class A {
                    static void plusOne(Box b, int n) {
                        int i = 0;
                        //@ loop_writes i, b.v;
                        while (i < n && b.v < 50) {
                            b.inc();
                            i++;
                        }
                        //@ assert b.get() == b.v + 1;
                    }

                    static void same(Box b, int n) {
                        int i = 0;
                        //@ loop_writes i, b.v;
                        while (i < n && b.v < 50) {
                            b.inc();
                            i++;
                        }
                        //@ assert b.get() == b.v;
                    }
                }
                """
                ,"/tt/A.java:27: verify: The prover cannot establish an assertion (Assert) in method plusOne",13
                );
    }
}
