package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3555 and ISSUE-3556: a model field's represents clause, and a spec case marked code, are
 *  assumed for an object only when the object's exact class is one of the classes from the reference's declared
 *  type up to the class that declares the clause or case. The guard is dropped when the field is static or the
 *  declared type is final (records, enums and anonymous classes are final). The tests whose result is a warning
 *  show a fact the prover must not prove (today's prover proves it, so no diagnostic is emitted and the test
 *  fails); the tests whose result is proved show a fact the rule keeps. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3555 extends EscBase {

    // ---- represents clauses chosen by the declared type (ISSUE-3555) ----

    /** Object o = e: o's toStringModeled is not Object's clause (true) when e's class says false, so the check warns. */
    @Test(timeout = 120000)
    public void testR1OptOutReadThroughObject() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class E {
                        //@ public represents toStringModeled = false;
                        //@ public represents modelString = "x".chars;
                        public E() { }
                        @Override
                        public String toString() { return "y"; }
                    }
                    public void m() {
                        E e = new E();
                        Object o = e;
                        //@ check o.toStringModeled;
                    }
                }
                """
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (Postcondition: $SPECS/java/lang/Object.jml:210:) in method toString",36
                ,"$SPECS/java/lang/Object.jml:210: verify: Associated declaration: /tt/TestJava.java:8:",11
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** o == e, yet e.toStringModeled and o.toStringModeled must not be proved different: the same object has one value. */
    @Test(timeout = 120000)
    public void testR2OptOutSameObjectTwoViews() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class E {
                        //@ public represents toStringModeled = false;
                        //@ public represents modelString = "x".chars;
                        public E() { }
                        @Override
                        public String toString() { return "y"; }
                    }
                    public void m() {
                        E e = new E();
                        Object o = e;
                        //@ check o == e && e.toStringModeled != o.toStringModeled;
                    }
                }
                """
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (Postcondition: $SPECS/java/lang/Object.jml:210:) in method toString",36
                ,"$SPECS/java/lang/Object.jml:210: verify: Associated declaration: /tt/TestJava.java:8:",11
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** No contradiction is left behind: after a false claim about the two views, a later check false still warns. */
    @Test(timeout = 120000)
    public void testR3OptOutNoContradictionLeft() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class E {
                        //@ public represents toStringModeled = false;
                        //@ public represents modelString = "x".chars;
                        public E() { }
                        @Override
                        public String toString() { return "y"; }
                    }
                    public void m() {
                        E e = new E();
                        Object o = e;
                        //@ check !e.toStringModeled && o.toStringModeled;
                        //@ check false;
                    }
                }
                """
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (Postcondition: $SPECS/java/lang/Object.jml:210:) in method toString",36
                ,"$SPECS/java/lang/Object.jml:210: verify: Associated declaration: /tt/TestJava.java:8:",11
                ,"/tt/TestJava.java:14: verify: The prover cannot establish an assertion (Assert) in method m",13
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** A P-typed view of a Q object does not get P's v = 1, and no contradiction is left: all three checks warn. */
    @Test(timeout = 120000)
    public void testR4UserClauseReadThroughSuperclass() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        //@ public model int v;
                        //@ public represents v = 1;
                    }
                    static class Q extends P {
                        //@ public represents v = 2;
                    }
                    static class R extends P {
                    }
                    public void m() {
                        Q q = new Q();
                        P p = q;
                        //@ check p.v == 1;
                        //@ check q.v == 2 && p.v == 1;
                        //@ check false;
                    }
                }
                """
                ,"/tt/TestJava.java:15: verify: The prover cannot establish an assertion (Assert) in method m",13
                ,"/tt/TestJava.java:16: verify: The prover cannot establish an assertion (Assert) in method m",13
                ,"/tt/TestJava.java:17: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** A P parameter may be a Q or an unseen subclass, so p.v == 1 is not proved. */
    @Test(timeout = 120000)
    public void testR5UserClauseOnParameter() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        //@ public model int v;
                        //@ public represents v = 1;
                    }
                    static class Q extends P {
                        //@ public represents v = 2;
                    }
                    static class R extends P {
                    }
                    public void m(P p) {
                        //@ check p.v == 1;
                    }
                }
                """
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** A cast of a final Q to P does not make q's v equal P's clause: the conjunction is not proved and no contradiction is left. */
    @Test(timeout = 120000)
    public void testR6UserClauseThroughCast() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        //@ public model int v;
                        //@ public represents v = 1;
                    }
                    static final class Q extends P {
                        //@ public represents v = 2;
                    }
                    static class R extends P {
                    }
                    public void m() {
                        Q q = new Q();
                        //@ check q.v == 2 && ((P) q).v == 1;
                        //@ check false;
                    }
                }
                """
                ,"/tt/TestJava.java:15: verify: The prover cannot establish an assertion (Assert) in method m",13
                ,"/tt/TestJava.java:14: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** The same through \old: a cast of a final Q parameter to P does not give P's clause; no contradiction is left. */
    @Test(timeout = 120000)
    public void testR7UserClauseThroughCastInOld() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        //@ public model int v;
                        //@ public represents v = 1;
                    }
                    static final class Q extends P {
                        //@ public represents v = 2;
                    }
                    static class R extends P {
                    }
                    public void m(Q q) {
                        //@ check \\old(q.v) == 2 && \\old(((P) q).v) == 1;
                        //@ check false;
                    }
                }
                """
                ,"/tt/TestJava.java:14: verify: The prover cannot establish an assertion (Assert) in method m",13
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** P.get ensures \result == v, but on a Q object get returns 1 and v is 2, so the postcondition is not proved for non-final P. */
    @Test(timeout = 120000)
    public void testR8UserClauseInsideMethodOfNonFinalClass() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        //@ public model int v;
                        //@ public represents v = 1;
                        //@ ensures \\result == v;
                        public int get() { return 1; }
                    }
                    static class Q extends P {
                        //@ public represents v = 2;
                    }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (Postcondition: /tt/TestJava.java:6:) in method get",28
                ,"/tt/TestJava.java:6: verify: Associated declaration: /tt/TestJava.java:7:",13
                );
    }

    /** Rule: the relational clause of a non-final P is not assumed for a P-typed reference to a Q (exact class Q is not P), so p.v > 0 warns. */
    @Test(timeout = 120000)
    public void testSuchThatSubclassClauseNotAssumedViaSuper() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        //@ public model int v;
                        //@ public represents v \\such_that v > 0;
                    }
                    static class Q extends P {
                        //@ public represents v \\such_that v < 0;
                    }
                    public void m() {
                        P p = new Q();
                        //@ check p.v > 0;
                    }
                }
                """
                ,"/tt/TestJava.java:12: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Control: a final class's relational clause is assumed for a reference of its own type, so f.v > 0 is proved (f.v < 0 still warns). */
    @Test(timeout = 120000)
    public void testSuchThatFinalClassControl() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class F {
                        //@ public model int v;
                        //@ public represents v \\such_that v > 0;
                    }
                    public void m() {
                        F f = new F();
                        //@ check f.v > 0;
                        //@ check f.v < 0;
                    }
                }
                """
                ,"/tt/TestJava.java:10: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Rule: B is final, so the clause of its superclass A (chain before interfaces) is assumed: b.v == 2 is proved, b.v == 1 and check false warn. */
    @Test(timeout = 120000)
    public void testSuperclassClauseBeforeInterfaceClause() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    interface I {
                        //@ public model instance int v;
                        //@ public represents v = 1;
                    }
                    static class A implements I {
                        //@ public represents v = 2;
                    }
                    static final class B extends A implements I {
                    }
                    public void m() {
                        B b = new B();
                        //@ check b.v == 2;
                        //@ check b.v == 1;
                        //@ check false;
                    }
                }
                """
                ,anyorder(
                 seq("/tt/TestJava.java:15: verify: The prover cannot establish an assertion (Assert) in method m",13)
                ,seq("/tt/TestJava.java:16: verify: The prover cannot establish an assertion (Assert) in method m",13)
                )
                );
    }

    /** Rule: new G<String>() has exact class G, which is the declaring class, so g.v == 1 is proved; a G<String> parameter may be a subclass, so it warns. */
    @Test(timeout = 120000)
    public void testGenericClassExactAndParameter() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class G<T> {
                        //@ public model int v;
                        //@ public represents v = 1;
                    }
                    public void m() {
                        G<String> g = new G<String>();
                        //@ check g.v == 1;
                    }
                    public void k(G<String> g) {
                        //@ check g.v == 1;
                    }
                }
                """
                ,"/tt/TestJava.java:12: verify: The prover cannot establish an assertion (Assert) in method k",13
                );
    }

    /** Rule: an anonymous class counts as final, so inside it v is its own 5 and the postcondition is proved; only the reachable check false warns. */
    @Test(timeout = 120000)
    public void testAnonymousClassCountsAsFinal() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        //@ public model int v;
                        //@ public represents v = 1;
                    }
                    public void m() {
                        P p = new P() {
                            //@ public represents v = 5;
                            /*@ ensures \\result == v; pure @*/
                            public int get() { return 5; }
                        };
                        //@ check false;
                    }
                }
                """
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Control: a static model field's static clause holds whatever the object, so S.sv == 3 is proved (S.sv == 4 still warns). */
    @Test(timeout = 120000)
    public void testStaticModelFieldControl() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class S {
                        //@ public static model int sv;
                        //@ public static represents sv = 3;
                    }
                    public void m() {
                        //@ check S.sv == 3;
                        //@ check S.sv == 4;
                    }
                }
                """
                ,"/tt/TestJava.java:9: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Control: a final class's clause is assumed for a parameter of its own type. */
    @Test(timeout = 120000)
    public void testC1FinalClassParameterControl() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class F {
                        //@ public model int v;
                        //@ public represents v = 1;
                    }
                    public void m(F f) {
                        //@ check f.v == 1;
                    }
                }
                """
                );
    }

    /** Control: after new P() and new Q() the exact classes are known, so p.v == 1 and q.v == 2 are both proved. */
    @Test(timeout = 120000)
    public void testC2ExactClassFromNewControl() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        //@ public model int v;
                        //@ public represents v = 1;
                    }
                    static class Q extends P {
                        //@ public represents v = 2;
                    }
                    static class R extends P {
                    }
                    public void m() {
                        P p = new P();
                        //@ check p.v == 1;
                        Q q = new Q();
                        //@ check q.v == 2;
                    }
                }
                """
                );
    }

    /** Control: R has no clause of its own and inherits P's; new R() read through its own type is proved. */
    @Test(timeout = 120000)
    public void testC3aSubclassInheritsClauseControl() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        //@ public model int v;
                        //@ public represents v = 1;
                    }
                    static class Q extends P {
                        //@ public represents v = 2;
                    }
                    static class R extends P {
                    }
                    public void m() {
                        R r = new R();
                        //@ check r.v == 1;
                    }
                }
                """
                );
    }

    /** Rule: p is declared P, and the exact class R is not P (the clause's declaring class), so P's clause is not assumed and the check warns. */
    @Test(timeout = 120000)
    public void testC3bSubclassViaSuperDoesNotGetSuperClause() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        //@ public model int v;
                        //@ public represents v = 1;
                    }
                    static class Q extends P {
                        //@ public represents v = 2;
                    }
                    static class R extends P {
                    }
                    public void m() {
                        R r = new R();
                        P p = r;
                        //@ check p.v == 1;
                    }
                }
                """
                ,"/tt/TestJava.java:15: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Rule: an R parameter may be an unseen subclass of R with its own clause, so r.v == 1 warns. */
    @Test(timeout = 120000)
    public void testC3cSubclassParameter() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        //@ public model int v;
                        //@ public represents v = 1;
                    }
                    static class Q extends P {
                        //@ public represents v = 2;
                    }
                    static class R extends P {
                    }
                    public void m(R r) {
                        //@ check r.v == 1;
                    }
                }
                """
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Control: inside a final class, a method's postcondition about the class's own model field is proved. */
    @Test(timeout = 120000)
    public void testC4FinalClassThisControl() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class P {
                        //@ public model int v;
                        //@ public represents v = 1;
                        //@ ensures \\result == v;
                        public int get() { return 1; }
                    }
                }
                """
                );
    }

    // ---- code-marked spec cases chosen by the declared type (ISSUE-3556) ----

    /** Rule: P.g's code case holds only when the exact class is P; a P-typed reference to a Q does not get result == 1, b == 2 is proved, check false warns. */
    @Test(timeout = 120000)
    public void testD1CodeSpecCaseNotAppliedToOverridingClass() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        /*@ code normal_behavior
                          @   ensures \\result == 1;
                          @ pure @*/
                        public int g() { return 1; }
                    }
                    static class Q extends P {
                        /*@ normal_behavior
                          @   ensures \\result == 2;
                          @ pure @*/
                        @Override
                        public int g() { return 2; }
                    }
                    public void m() {
                        Q q = new Q();
                        P p = q;
                        int a = p.g();
                        int b = q.g();
                        //@ check a == 1;
                        //@ check b == 2;
                        //@ check false;
                    }
                    public void n(P p) {
                        int a = p.g();
                        //@ check a == 1;
                    }
                }
                """
                ,"/tt/TestJava.java:10: warning: [strict-jml] Method g overrides parent class methods and so its specification should begin with 'also' (tt.TestJava.Q.g() overrides tt.TestJava.P.g())",13
                ,anyorder(
                 seq("/tt/TestJava.java:21: verify: The prover cannot establish an assertion (Assert) in method m",13)
                ,seq("/tt/TestJava.java:23: verify: The prover cannot establish an assertion (Assert) in method m",13)
                ,seq("/tt/TestJava.java:27: verify: The prover cannot establish an assertion (Assert) in method n",13)
                )
                );
    }

    /** Control: a code case on a final class holds for a call through its own type, so a == 1 is proved (a == 2 still warns). */
    @Test(timeout = 120000)
    public void testCodeSpecCaseOnFinalClassControl() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class F {
                        /*@ code normal_behavior
                          @   ensures \\result == 1;
                          @ pure @*/
                        public int g() { return 1; }
                    }
                    public void m(F f) {
                        int a = f.g();
                        //@ check a == 1;
                        //@ check a == 2;
                    }
                }
                """
                ,"/tt/TestJava.java:12: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Control: after new P() the exact class is P, the declaring class, so the code case applies and a == 1 is proved (a == 2 still warns). */
    @Test(timeout = 120000)
    public void testCodeSpecCaseExactClassFromNewControl() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class P {
                        /*@ code normal_behavior
                          @   ensures \\result == 1;
                          @ pure @*/
                        public int g() { return 1; }
                    }
                    public void m() {
                        P p = new P();
                        int a = p.g();
                        //@ check a == 1;
                        //@ check a == 2;
                    }
                }
                """
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Rule: Object.hashCode's code case (result == identityHashCode) is for exact class Object only, so an Object-typed K does not get it and the check warns. */
    @Test(timeout = 120000)
    public void testHashCodeCodeCaseNotAppliedToOverridingClass() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class K {
                        //@ public represents theHashCode = 7;
                        /*@ also public normal_behavior ensures \\result == 7; pure @*/
                        public int hashCode() { return 7; }
                    }
                    public void m() {
                        Object o = new K();
                        int h = o.hashCode();
                        //@ check h == System.identityHashCode(o);
                    }
                }
                """
                ,"/tt/TestJava.java:11: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Rule: a K-typed call gets K's own result == 7, so h == 7 is proved (h == 8 still warns, so the proof is not vacuous). */
    @Test(timeout = 120000)
    public void testHashCodeOwnSpecThroughOwnTypeControl() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class K {
                        //@ public represents theHashCode = 7;
                        /*@ also public normal_behavior ensures \\result == 7; pure @*/
                        public int hashCode() { return 7; }
                    }
                    public void n(K k) {
                        int h = k.hashCode();
                        //@ check h == 7;
                        //@ check h == 8;
                    }
                }
                """
                ,"/tt/TestJava.java:11: verify: The prover cannot establish an assertion (Assert) in method n",13
                );
    }

    // ---- relational (\such_that) clauses: the fact is assumed against the read's receiver (ISSUE-3564) ----

    /** A nullable reference-typed model field with a \such_that clause is read through a final class: o instanceof String is proved, o == null and false warn. */
    @Test(timeout = 120000)
    public void testSuchThatReferenceNullableField() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class F {
                        //@ public model nullable Object o;
                        //@ public represents o \\such_that o instanceof String;
                    }
                    public void m() { F f = new F(); //@ check f.o instanceof String;
                        //@ check f.o == null;
                        //@ check false;
                    }
                }
                """
                ,"/tt/TestJava.java:9: verify: The prover cannot establish an assertion (Assert) in method m",13
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** An explicit this.v in a \such_that clause is read against the receiver: f.v > 0 is proved, f.v < 0 and false warn. */
    @Test(timeout = 120000)
    public void testSuchThatExplicitThis() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class F {
                        //@ public model int v;
                        //@ public represents v \\such_that this.v > 0;
                    }
                    public void m() { F f = new F(); //@ check f.v > 0;
                        //@ check f.v < 0;
                        //@ check false;
                    }
                }
                """
                ,"/tt/TestJava.java:9: verify: The prover cannot establish an assertion (Assert) in method m",13
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** A non-final class's \such_that clause holds for new F() (exact class F): f.v > 0 is proved, f.v < 0 and false warn. */
    @Test(timeout = 120000)
    public void testSuchThatNonFinalClassExactClassFromNew() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class F {
                        //@ public model int v;
                        //@ public represents v \\such_that v > 0;
                    }
                    public void m() { F f = new F(); //@ check f.v > 0;
                        //@ check f.v < 0;
                        //@ check false;
                    }
                }
                """
                ,"/tt/TestJava.java:9: verify: The prover cannot establish an assertion (Assert) in method m",13
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Inside the final class, both this.v and bare v read the \such_that clause: both are proved, v < 0 and false warn. */
    @Test(timeout = 120000)
    public void testSuchThatReadInsideClassThisAndBare() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class F {
                        //@ public model int v;
                        //@ public represents v \\such_that v > 0;
                        void g() { //@ check this.v > 0;
                            //@ check v > 0;
                            //@ check v < 0;
                            //@ check false;
                        }
                    }
                }
                """
                ,"/tt/TestJava.java:9: verify: The prover cannot establish an assertion (Assert) in method g",17
                ,"/tt/TestJava.java:8: verify: The prover cannot establish an assertion (Assert) in method g",17
                );
    }

    /** Two receivers: the clause is assumed per receiver (a.v > a.k and b.v > b.k proved), not a.v > b.k, and false warns. */
    @Test(timeout = 120000)
    public void testSuchThatTwoReceivers() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class F {
                        //@ public model int v;
                        public int k; //@ in v;
                        //@ public represents v \\such_that v > k;
                    }
                    public void m(F a, F b) { //@ assume a != null && b != null && a != b;
                        //@ check a.v > a.k;
                        //@ check b.v > b.k;
                        //@ check a.v > b.k;
                        //@ check false;
                    }
                }
                """
                ,"/tt/TestJava.java:12: verify: The prover cannot establish an assertion (Assert) in method m",13
                ,"/tt/TestJava.java:11: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** A read under \old in a postcondition sees the clause: \old(f.v) > 0 is proved, \old(f.v) < 0 and false are not. */
    @Test(timeout = 120000)
    public void testSuchThatReadUnderOld() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class F {
                        //@ public model int v;
                        //@ public represents v \\such_that v > 0;
                    }
                    //@ requires f != null;
                    //@ ensures \\old(f.v) > 0;
                    public void m(F f) { }
                    //@ requires f != null;
                    //@ ensures \\old(f.v) < 0;
                    public void n(F f) { }
                    //@ requires f != null;
                    //@ ensures false;
                    public void p(F f) { }
                }
                """
                ,"/tt/TestJava.java:12: verify: The prover cannot establish an assertion (Postcondition: /tt/TestJava.java:11:) in method n",17
                ,"/tt/TestJava.java:11: verify: Associated declaration: /tt/TestJava.java:12:",9
                ,"/tt/TestJava.java:15: verify: The prover cannot establish an assertion (Postcondition: /tt/TestJava.java:14:) in method p",17
                ,"/tt/TestJava.java:14: verify: Associated declaration: /tt/TestJava.java:15:",9
                );
    }
}
