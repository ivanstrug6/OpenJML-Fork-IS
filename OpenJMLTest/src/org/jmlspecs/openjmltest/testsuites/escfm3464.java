package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3464: when a branch changes nothing, a pure method's result at the branch join is the same as
 *  on the unchanged branch, whichever of the two heap versions of the function is created first. The shape is a
 *  method with "if (i >= 0) { } else { c.v = 1; }" that assigns only c.v and ensures
 *  "i >= 0 ==> (\forall int k; f(b,k) == \old(f(b,k)))" for a pure f. Each test pairs a true claim, which must
 *  prove, with a false twin that must be reported at its method, so a test that passes because nothing is checked
 *  is visible. The first test creates the join heap's function first; the second creates the entry heap's first;
 *  the third is the ground twin of the first. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3464 extends EscBase {

    /** The join-heap function is created first, because the postcondition's f(b,k) is left of ==. On the i >= 0 path
     *  nothing is assigned, so every f(b,k) is unchanged and mJoinFirst proves. mJoinFirstWrongOld compares f(b,k) with
     *  the old f(b,k+1), which is not unchanged, so its postcondition is reported. */
    @Test(timeout = 120000)
    public void testJoinHeapFirstQuantified() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                final class Cell { int v; }
                public class A {
                    /*@ normal_behavior ensures true; pure @*/ static int f(Cell b, int k) { return b.v == k ? 1 : 0; }

                    /*@ normal_behavior
                      @   assignable c.v;
                      @   ensures i >= 0 ==> (\\forall int k; f(b, k) == \\old(f(b, k)));
                      @*/
                    static void mJoinFirst(Cell b, Cell c, int i) {
                        if (i >= 0) { } else { c.v = 1; }
                    }

                    /*@ normal_behavior
                      @   assignable c.v;
                      @   ensures i >= 0 ==> (\\forall int k; f(b, k) == \\old(f(b, k + 1)));
                      @*/
                    static void mJoinFirstWrongOld(Cell b, Cell c, int i) {
                        if (i >= 0) { } else { c.v = 1; }
                    }
                }
                """
                ,"/tt/A.java:19: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:17:) in method mJoinFirstWrongOld",17
                ,"/tt/A.java:17: verify: Associated declaration: /tt/A.java:19:",11
                );
    }

    /** As the first test, but the requires applies f in the entry heap first, so that function is created before the
     *  join heap's. mEntryFirst proves. mElsePath claims the same for i < 0, where c.v is written and c may be b, so
     *  f(b,k) may change and its postcondition is reported. */
    @Test(timeout = 120000)
    public void testEntryHeapFirst() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                final class Cell { int v; }
                public class A {
                    /*@ normal_behavior ensures true; pure @*/ static int f(Cell b, int k) { return b.v == k ? 1 : 0; }

                    /*@ normal_behavior
                      @   requires f(b, 0) == f(b, 0);
                      @   assignable c.v;
                      @   ensures i >= 0 ==> (\\forall int k; f(b, k) == \\old(f(b, k)));
                      @*/
                    static void mEntryFirst(Cell b, Cell c, int i) {
                        if (i >= 0) { } else { c.v = 1; }
                    }

                    /*@ normal_behavior
                      @   assignable c.v;
                      @   ensures i < 0 ==> (\\forall int k; f(b, k) == \\old(f(b, k)));
                      @*/
                    static void mElsePath(Cell b, Cell c, int i) {
                        if (i >= 0) { } else { c.v = 1; }
                    }
                }
                """
                ,"/tt/A.java:20: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:18:) in method mElsePath",17
                ,"/tt/A.java:18: verify: Associated declaration: /tt/A.java:20:",11
                );
    }

    /** The ground twin of the first test: f(b,0) is unchanged on the i >= 0 path, so mGround proves. */
    @Test(timeout = 120000)
    public void testGroundTwin() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                final class Cell { int v; }
                public class A {
                    /*@ normal_behavior ensures true; pure @*/ static int f(Cell b, int k) { return b.v == k ? 1 : 0; }

                    /*@ normal_behavior
                      @   assignable c.v;
                      @   ensures i >= 0 ==> f(b, 0) == \\old(f(b, 0));
                      @*/
                    static void mGround(Cell b, Cell c, int i) {
                        if (i >= 0) { } else { c.v = 1; }
                    }
                }
                """
                );
    }
}
