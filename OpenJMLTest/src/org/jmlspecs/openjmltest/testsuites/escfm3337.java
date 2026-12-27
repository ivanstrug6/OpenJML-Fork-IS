package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3337 (and 3324 case U4): a quantified fact about a list, known before a heap change that
 *  cannot touch that list, must still be known after the change. Each ground variant (a single index in
 *  place of the quantifier) proves today; each control has a heap change that may change the list and must
 *  be reported. A test marked RED-expected fails on the unfixed prover. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3337 extends EscBase {

    /** Twin of d2: the invariant's quantified fact asserted with no heap change in between; proves. */
    @Test(timeout = 120000)
    public void testD0Proves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                final class Cell { int v; /*@ normal_behavior ensures v == 0; pure @*/ Cell() { } }
                record BoxA(/*@ spec_public @*/ java.util.List<String> xs) {
                    //@ invariant xs != null && (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null);
                    /*@ normal_behavior
                      @   requires xs != null && (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null);
                      @   ensures this.xs() == xs;
                      @*/
                    /*@ pure @*/ BoxA(java.util.List<String> xs) { this.xs = xs; /*@ assume xs != null && (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null); @*/ }
                    /*@ public normal_behavior
                      @   ensures \\result == xs;
                      @*/
                    /*@ strictly_pure @*/ public java.util.List<String> xs() { return xs; }
                }
                public class A {
                    /*@ pure @*/ static int d0(BoxA p) {
                        //@ assert (\\forall int i; 0 <= i && i < p.xs.size(); p.xs.get(i) != null);
                        return 0;
                    }
                }
                """
                );
    }

    /** RED-expected: as d0, after `new Cell()` (a heap change that cannot touch the list). */
    @Test(timeout = 120000)
    public void testD2Proves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                final class Cell { int v; /*@ normal_behavior ensures v == 0; pure @*/ Cell() { } }
                record BoxA(/*@ spec_public @*/ java.util.List<String> xs) {
                    //@ invariant xs != null && (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null);
                    /*@ normal_behavior
                      @   requires xs != null && (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null);
                      @   ensures this.xs() == xs;
                      @*/
                    /*@ pure @*/ BoxA(java.util.List<String> xs) { this.xs = xs; /*@ assume xs != null && (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null); @*/ }
                    /*@ public normal_behavior
                      @   ensures \\result == xs;
                      @*/
                    /*@ strictly_pure @*/ public java.util.List<String> xs() { return xs; }
                }
                public class A {
                    /*@ pure @*/ static int d2(BoxA p) {
                        Cell b = new Cell();
                        //@ assert (\\forall int i; 0 <= i && i < p.xs.size(); p.xs.get(i) != null);
                        return 0;
                    }
                }
                """
                );
    }

    /** Twin of d2: a single index in place of the quantifier; proves. */
    @Test(timeout = 120000)
    public void testD2gProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                final class Cell { int v; /*@ normal_behavior ensures v == 0; pure @*/ Cell() { } }
                record BoxA(/*@ spec_public @*/ java.util.List<String> xs) {
                    //@ invariant xs != null && (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null);
                    /*@ normal_behavior
                      @   requires xs != null && (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null);
                      @   ensures this.xs() == xs;
                      @*/
                    /*@ pure @*/ BoxA(java.util.List<String> xs) { this.xs = xs; /*@ assume xs != null && (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null); @*/ }
                    /*@ public normal_behavior
                      @   ensures \\result == xs;
                      @*/
                    /*@ strictly_pure @*/ public java.util.List<String> xs() { return xs; }
                }
                public class A {
                    /*@ pure @*/ static int d2g(BoxA p) {
                        Cell b = new Cell();
                        //@ assert 0 < p.xs.size() ==> p.xs.get(0) != null;
                        return 0;
                    }
                }
                """
                );
    }

    /** Control: the invariant says only xs != null, so the quantified fact does not follow and must be reported. */
    @Test(timeout = 120000)
    public void testD2ctlFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                final class Cell { int v; /*@ normal_behavior ensures v == 0; pure @*/ Cell() { } }
                record BoxN(/*@ spec_public @*/ java.util.List<String> xs) {
                    //@ invariant xs != null;
                    /*@ normal_behavior
                      @   requires xs != null;
                      @   ensures this.xs() == xs;
                      @*/
                    /*@ pure @*/ BoxN(java.util.List<String> xs) { this.xs = xs; /*@ assume xs != null; @*/ }
                    /*@ public normal_behavior
                      @   ensures \\result == xs;
                      @*/
                    /*@ strictly_pure @*/ public java.util.List<String> xs() { return xs; }
                }
                public class A {
                    /*@ pure @*/ static int d2ctl(BoxN p) {
                        Cell b = new Cell();
                        //@ assert (\\forall int i; 0 <= i && i < p.xs.size(); p.xs.get(i) != null);
                        return 0;
                    }
                }
                """
                ,"/tt/A.java:19: verify: The prover cannot establish an assertion (Assert) in method d2ctl",13
                );
    }

    /** Twin of q2: the quantified requires asserted with no heap change in between (plain requires, no invariant); proves. */
    @Test(timeout = 120000)
    public void testQ0Proves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                final class Cell { int v; /*@ normal_behavior ensures v == 0; pure @*/ Cell() { } }
                public class A {
                    /*@ requires (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null); @*/
                    static void q0(List<String> xs) {
                        //@ assert (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null);
                    }
                }
                """
                );
    }

    /** RED-expected: as q0, after `new Cell()`. */
    @Test(timeout = 120000)
    public void testQ2Proves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                final class Cell { int v; /*@ normal_behavior ensures v == 0; pure @*/ Cell() { } }
                public class A {
                    /*@ requires (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null); @*/
                    static void q2(List<String> xs) {
                        Cell b = new Cell();
                        //@ assert (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null);
                    }
                }
                """
                );
    }

    /** Twin of q2: a single index in place of the quantifier; proves. */
    @Test(timeout = 120000)
    public void testQ2gProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                final class Cell { int v; /*@ normal_behavior ensures v == 0; pure @*/ Cell() { } }
                public class A {
                    /*@ requires (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null); @*/
                    static void q2g(List<String> xs) {
                        Cell b = new Cell();
                        //@ assert 0 < xs.size() ==> xs.get(0) != null;
                    }
                }
                """
                );
    }

    /** Control: the asserted quantifier also claims c.v == 0 for an unconstrained c; must be reported. */
    @Test(timeout = 120000)
    public void testQ2ctlFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                final class Cell { int v; /*@ normal_behavior ensures v == 0; pure @*/ Cell() { } }
                public class A {
                    /*@ requires (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null); @*/
                    static void q2ctl(List<String> xs, Cell c) {
                        Cell b = new Cell();
                        //@ assert (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null && c.v == 0);
                    }
                }
                """
                ,"/tt/A.java:8: verify: The prover cannot establish an assertion (Assert) in method q2ctl",13
                );
    }

    /** Control: the heap change is a call that may change the list (assignable xs.objectState, no ensures); the quantified fact must not be carried across it. */
    @Test(timeout = 120000)
    public void testQcallMayChangeFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                public class A {
                    /*@ private normal_behavior
                      @   assignable xs.objectState;
                      @*/
                    private static void touch(List<String> xs) { //@ assume false;
                    }
                    /*@ requires (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null); @*/
                    static void qcall(List<String> xs) {
                        touch(xs);
                        //@ assert (\\forall int i; 0 <= i && i < xs.size(); xs.get(i) != null);
                    }
                }
                """
                ,"/tt/A.java:12: verify: The prover cannot establish an assertion (Assert) in method qcall",13
                );
    }

    /** RED-expected (3324 U4): the callee keeps every element of p; the caller, after an if/else whose other branch only reads d, states the same. */
    @Test(timeout = 120000)
    public void testU4Proves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                final class FN { }
                public class A {
                    /*@ private normal_behavior
                      @   assignable p.objectState;
                      @   ensures (\\forall int k; 0 <= k && k < \\old(p.size()); p.get(k) == \\old(p.get(k)));
                      @*/
                    private static void pushOne(List<FN> p, FN n) { //@ assume false;
                    }

                    /*@ private normal_behavior
                      @   requires (Object) d != (Object) p;
                      @   assignable d.objectState, p.objectState;
                      @   ensures (\\forall int k; 0 <= k && k < \\old(p.size()); p.get(k) == \\old(p.get(k)));
                      @*/
                    private static void m(List<Object> d, List<FN> p, FN n, Object x, int i) {
                        if (i >= 0) {
                            d.size();
                        } else {
                            pushOne(p, n);
                        }
                    }
                }
                """
                );
    }

    /** Twin of u4: the same clauses over a single index; proves. */
    @Test(timeout = 120000)
    public void testU4gProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                final class FN { }
                public class A {
                    /*@ private normal_behavior
                      @   assignable p.objectState;
                      @   ensures 0 < \\old(p.size()) ==> (0 < p.size() && p.get(0) == \\old(p.get(0)));
                      @*/
                    private static void pushOne(List<FN> p, FN n) { //@ assume false;
                    }

                    /*@ private normal_behavior
                      @   requires (Object) d != (Object) p;
                      @   assignable d.objectState, p.objectState;
                      @   ensures 0 < \\old(p.size()) ==> (0 < p.size() && p.get(0) == \\old(p.get(0)));
                      @*/
                    private static void m(List<Object> d, List<FN> p, FN n, Object x, int i) {
                        if (i >= 0) {
                            d.size();
                        } else {
                            pushOne(p, n);
                        }
                    }
                }
                """
                );
    }

    /** Control: the callee gives no fact about p's elements; the caller's clause must be reported. */
    @Test(timeout = 120000)
    public void testU4ctlFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                final class FN { }
                public class A {
                    /*@ private normal_behavior
                      @   assignable p.objectState;

                      @*/
                    private static void pushOne(List<FN> p, FN n) { //@ assume false;
                    }

                    /*@ private normal_behavior
                      @   requires (Object) d != (Object) p;
                      @   assignable d.objectState, p.objectState;
                      @   ensures (\\forall int k; 0 <= k && k < \\old(p.size()); p.get(k) == \\old(p.get(k)));
                      @*/
                    private static void m(List<Object> d, List<FN> p, FN n, Object x, int i) {
                        if (i >= 0) {
                            d.size();
                        } else {
                            pushOne(p, n);
                        }
                    }
                }
                """
                ,"/tt/A.java:17: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:15:) in method m",25
                ,"/tt/A.java:15: verify: Associated declaration: /tt/A.java:17:",11
                );
    }
}
