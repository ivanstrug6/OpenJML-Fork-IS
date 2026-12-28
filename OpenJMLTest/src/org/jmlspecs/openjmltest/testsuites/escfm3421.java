package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3421: a clause the verifier cannot translate must never be silently dropped. The
 *  well-founded order <<< and <<<=, \space, \duration, \working_space and bitwise operators on \bigint are
 *  translated as unknown values: the prover knows nothing about them, so the method gets a normal
 *  verdict. Every other untranslatable construct (the lock-ordering operators <# and <#=, \max(\lockset),
 *  \reach, \not_assigned, \only_assigned, \only_captured, a duration clause, and the unknown-value
 *  constructs inside a quantifier body) is refused: a method that reaches such a clause, whether it must
 *  establish it or assumes it, gets an error at the untranslatable expression naming what is not
 *  implemented and no other output, and the compile exits with status 1. Methods that do not reach the
 *  clause keep their verdicts. A test marked RED-expected fails on the unfixed prover. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3421 extends EscBase {

    /** RED-expected: \space(a) is an unknown long, so ensures \space(a) == 12345 is reported; today the clause is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testSpaceEnsuresFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ ensures \\space(a) == 12345;
                    public void m(Object a) { }
                }
                """
                ,"/tt/A.java:5: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:4:) in method m",17
                ,"/tt/A.java:4: verify: Associated declaration: /tt/A.java:5:",9
                );
    }

    /** RED-expected: \duration(f()) is an unknown long, so assert \duration(f()) < 0 is reported; today the assert is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testDurationAssertFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ public normal_behavior
                    //@   ensures \\result == 1;
                    public /*@ pure @*/ int f() { return 1; }

                    public void m() {
                        //@ assert \\duration(f()) < 0;
                    }
                }
                """
                ,"/tt/A.java:9: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** RED-expected: a <<< b is an unknown boolean, so ensures a <<< b is reported; today a <<< b is translated as true and the method passes. */
    @Test(timeout = 120000)
    public void testWellFoundedEnsuresFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ ensures a <<< b;
                    public void m(int a, int b) { }
                }
                """
                ,"/tt/A.java:5: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:4:) in method m",17
                ,"/tt/A.java:4: verify: Associated declaration: /tt/A.java:5:",9
                );
    }

    /** RED-expected: a <<< b is an unknown boolean, so requires !(a <<< b) does not give ensures false, which is reported; today a <<< b is translated as true, the precondition is false and the method passes vacuously. */
    @Test(timeout = 120000)
    public void testWellFoundedRequiresFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ requires !(a <<< b);
                    //@ ensures false;
                    public void m(int a, int b) { }
                }
                """
                ,"/tt/A.java:6: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:5:) in method m",17
                ,"/tt/A.java:5: verify: Associated declaration: /tt/A.java:6:",9
                );
    }

    /** Control: \space(a) is an unknown long, so requires \space(a) < 1000 with ensures true proves with no output. */
    @Test(timeout = 120000)
    public void testSpaceRequiresProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ requires \\space(a) < 1000;
                    //@ ensures true;
                    public void m(Object a) { }
                }
                """
                );
    }

    /** RED-expected: an assert using \max(\lockset) is refused; today it is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testAssertRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public void m(Object a) {
                        //@ assert \\max(\\lockset) == a;
                    }
                }
                """
                ,"/tt/A.java:5: error: The verifier cannot check this method: Not implemented for static checking: assert statement containing \\max",24
                );
    }

    /** RED-expected: an ensures using \max(\lockset) is refused; today it is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testEnsuresRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ ensures \\max(\\lockset) == a;
                    public void m(Object a) { }
                }
                """
                ,"/tt/A.java:4: error: The verifier cannot check this method: Not implemented for static checking: ensures clause containing \\max",21
                );
    }

    /** RED-expected: an ensures with \old of a \max(\lockset) comparison is refused; today it is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testEnsuresOldRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public /*@ nullable @*/ Object a;

                    //@ ensures \\old(\\max(\\lockset) == a);
                    public void m() { }
                }
                """
                ,"/tt/A.java:6: error: The verifier cannot check this method: Not implemented for static checking: ensures clause containing \\max",26
                );
    }

    /** RED-expected: a signals clause using \max(\lockset) is refused; today it is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testSignalsRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ public behavior
                    //@   signals (RuntimeException e) \\max(\\lockset) == a;
                    public void m(Object a) { throw new RuntimeException(); }
                }
                """
                ,"/tt/A.java:5: error: The verifier cannot check this method: Not implemented for static checking: signals clause containing \\max",44
                );
    }

    /** RED-expected: an instance invariant using the lock-ordering operator <# is reached by the constructor and by m, so both are refused at the invariant. */
    @Test(timeout = 120000)
    public void testInvariantRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public /*@ nullable @*/ Object a;
                    public /*@ nullable @*/ Object b;

                    //@ public invariant a <# b;

                    public A() { a = null; }

                    public void m() { a = new Object(); }
                }
                """
                ,"/tt/A.java:7: error: The verifier cannot check this method: Not implemented for static checking: invariant clause containing Lock ordering operations",28
                ,"/tt/A.java:7: error: The verifier cannot check this method: Not implemented for static checking: invariant clause containing Lock ordering operations",28
                );
    }

    /** A static invariant using the lock-ordering operator <# is refused at the invariant for m; the implicit default constructor is pure and is not checked against it. */
    @Test(timeout = 120000)
    public void testStaticInvariantLockRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public static /*@ nullable @*/ Object x;
                    public static /*@ nullable @*/ Object y;

                    //@ public static invariant x <# y;

                    public static void m() { x = new Object(); }
                }
                """
                ,"/tt/A.java:7: error: The verifier cannot check this method: Not implemented for static checking: invariant clause containing Lock ordering operations",35
                );
    }

    /** An explicit constructor without a spec is not pure, so the static invariant using <# is refused for it as well as for m. */
    @Test(timeout = 120000)
    public void testStaticInvariantLockRefusedExplicitConstructor() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public static /*@ nullable @*/ Object x;
                    public static /*@ nullable @*/ Object y;

                    //@ public static invariant x <# y;

                    public static void m() { x = new Object(); }
                    public A() { }
                }
                """
                ,"/tt/A.java:7: error: The verifier cannot check this method: Not implemented for static checking: invariant clause containing Lock ordering operations",35
                ,"/tt/A.java:7: error: The verifier cannot check this method: Not implemented for static checking: invariant clause containing Lock ordering operations",35
                );
    }

    /** RED-expected: a constraint using \max(\lockset) is reached by m, so m is refused; a constructor is not bound by a constraint and passes. */
    @Test(timeout = 120000)
    public void testConstraintRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public /*@ nullable @*/ Object a;

                    //@ public constraint \\max(\\lockset) == a;

                    public void m() { a = new Object(); }
                }
                """
                ,"/tt/A.java:6: error: The verifier cannot check this method: Not implemented for static checking: constraint clause containing \\max",31
                );
    }

    /** RED-expected: an initially clause using \max(\lockset) is reached by the constructor, so the constructor is refused. */
    @Test(timeout = 120000)
    public void testInitiallyRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public /*@ nullable @*/ Object a;

                    //@ public initially \\max(\\lockset) == a;

                    public A() { a = null; }
                }
                """
                ,"/tt/A.java:6: error: The verifier cannot check this method: Not implemented for static checking: initially clause containing \\max",30
                );
    }

    /** RED-expected: the caller reaches the callee's two requires clauses using \max(\lockset) and is refused at each; today both are dropped and assert false after the call passes. */
    @Test(timeout = 120000)
    public void testCalleeTwoCasesRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public interface I {
                        //@ public normal_behavior
                        //@   requires \\max(\\lockset) == a;
                        //@   ensures \\result == 1;
                        //@ also public normal_behavior
                        //@   requires !(\\max(\\lockset) == a);
                        //@   ensures \\result == 2;
                        /*@ pure @*/ int f(Object a);
                    }

                    public void caller(I i, Object a) {
                        int r = i.f(a);
                        //@ assert false;
                    }
                }
                """
                ,"/tt/A.java:6: error: The verifier cannot check this method: Not implemented for static checking: requires clause containing \\max",28
                ,"/tt/A.java:9: error: The verifier cannot check this method: Not implemented for static checking: requires clause containing \\max",30
                );
    }

    /** RED-expected: a ghost set using \max(\lockset) is refused; today it is dropped and assert !g passes. */
    @Test(timeout = 120000)
    public void testGhostSetRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public void m(Object a) {
                        //@ ghost boolean g = false;
                        //@ set g = (\\max(\\lockset) == a);
                        //@ assert !g;
                    }
                }
                """
                ,"/tt/A.java:6: error: The verifier cannot check this method: Not implemented for static checking: set statement containing \\max",26
                );
    }

    /** RED-expected: an assert using the lock-ordering operator <# is refused; today it is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testLockAssertRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public void m(Object a, Object b) {
                        //@ assert a <# b;
                    }
                }
                """
                ,"/tt/A.java:5: error: The verifier cannot check this method: Not implemented for static checking: assert statement containing Lock ordering operations",22
                );
    }

    /** RED-expected: a duration clause is refused; today it is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testDurationClauseRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ requires true; duration 1; ensures true;
                    public void m(Object a) { }
                }
                """
                ,"/tt/A.java:4: error: The verifier cannot check this method: Not implemented for static checking: duration clause",24
                );
    }

    /** RED-expected: the method's own requires using \max(\lockset) is refused; today it is dropped and ensures true proves. */
    @Test(timeout = 120000)
    public void testOwnRequiresRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ requires \\max(\\lockset) == a;
                    //@ ensures true;
                    public void m(Object a) { }
                }
                """
                ,"/tt/A.java:4: error: The verifier cannot check this method: Not implemented for static checking: requires clause containing \\max",22
                );
    }

    /** RED-expected: an assume using \max(\lockset) is refused, with no report for the assert false after it; today the assume is dropped and only the assert is reported. */
    @Test(timeout = 120000)
    public void testAssumeRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public void m(Object a) {
                        //@ assume \\max(\\lockset) == a;
                        //@ assert false;
                    }
                }
                """
                ,"/tt/A.java:5: error: The verifier cannot check this method: Not implemented for static checking: assume statement containing \\max",24
                );
    }

    /** RED-expected: the caller reaches the callee's ensures using \max(\lockset) at the call and is refused at that clause, with no report for its assert; today the ensures is dropped and only the assert is reported. */
    @Test(timeout = 120000)
    public void testCalleeEnsuresRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public interface I {
                        //@ ensures \\result == 1 & \\max(\\lockset) == a;
                        int f(Object a);
                    }

                    public void caller(I i, Object a) {
                        int r = i.f(a);
                        //@ assert r == 1;
                    }
                }
                """
                ,"/tt/A.java:5: error: The verifier cannot check this method: Not implemented for static checking: ensures clause containing \\max",40
                );
    }

    /** RED-expected: \space inside a quantifier body is refused; today the assert is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testQuantifiedSpaceRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ public normal_behavior
                    //@   ensures \\result == i;
                    public /*@ pure @*/ int p(int i) { return i; }

                    public void m(Object a) {
                        //@ assert (\\forall int i; 0 <= i && i < 1; p(i) == \\space(a));
                    }
                }
                """
                ,"/tt/A.java:9: error: The verifier cannot check this method: Not implemented for static checking: assert statement containing \\space",67
                );
    }

    /** RED-expected: an assert using \reach is refused; today it is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testReachRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public void m(Object a) {
                        //@ assert \\reach(a) != null;
                    }
                }
                """
                ,"/tt/A.java:5: error: The verifier cannot check this method: Not implemented for static checking: assert statement containing \\reach",26
                );
    }

    /** RED-expected: an assert using \not_assigned is refused; today it is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testNotAssignedRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    public void m() {
                        //@ assert \\not_assigned(f);
                    }
                }
                """
                ,"/tt/A.java:7: error: The verifier cannot check this method: Not implemented for static checking: assert statement containing \\not_assigned",33
                );
    }

    /** RED-expected: an assert using \only_assigned is refused; today it is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testOnlyAssignedRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int f;

                    public void m() {
                        //@ assert \\only_assigned(f);
                    }
                }
                """
                ,"/tt/A.java:7: error: The verifier cannot check this method: Not implemented for static checking: assert statement containing \\only_assigned",34
                );
    }

    /** RED-expected: an assert using \only_captured is refused; today it is dropped and the method passes. */
    @Test(timeout = 120000)
    public void testOnlyCapturedRefused() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public void m(Object a) {
                        //@ assert \\only_captured(a);
                    }
                }
                """
                ,"/tt/A.java:5: error: The verifier cannot check this method: Not implemented for static checking: assert statement containing \\only_captured",34
                );
    }

    /** RED-expected: in a class where one method is refused, a method without the construct keeps its PASS and another keeps its postcondition failure. */
    @Test(timeout = 120000)
    public void testOtherMethodsKeepVerdicts() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ ensures \\max(\\lockset) == a;
                    public void refused(Object a) { }

                    //@ ensures true;
                    public void proves(Object a) { }

                    //@ ensures a == null;
                    public void fails(Object a) { }
                }
                """
                ,"/tt/A.java:4: error: The verifier cannot check this method: Not implemented for static checking: ensures clause containing \\max",21
                ,"/tt/A.java:11: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:10:) in method fails",17
                ,"/tt/A.java:10: verify: Associated declaration: /tt/A.java:11:",9
                );
    }

    /** Control: a refused construct appears only in the spec of a method that tested does not call, so tested keeps its PASS. */
    @Test(timeout = 120000)
    public void testUncalledSpecProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public interface I {
                        //@ requires \\max(\\lockset) == a;
                        //@ ensures \\max(\\lockset) == a;
                        void g(Object a);
                    }

                    //@ ensures \\result == 1;
                    public int tested() { return 1; }
                }
                """
                );
    }
}
