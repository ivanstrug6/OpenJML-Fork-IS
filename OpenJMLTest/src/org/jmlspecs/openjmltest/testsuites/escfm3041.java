package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3041: a quantifier containing a method call inside a model method body, or inside a
 *  library model body such as Stream.anyMatch's, must reach the solver as a well formed script, so that
 *  the method gets a verdict (no "unknown constant"). */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3041 extends EscBase {

    @Test(timeout = 120000)
    public void testQuantifierInModelBodyGetsVerdict() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                public class A {
                    public final List<A> children;
                    public A(List<A> c) { children = c; }
                    /*@ public static model pure boolean ok(A n) {
                      @     return n != null && n.children != null
                      @         && (\\forall int i; 0 <= i && i < n.children.size(); ok(n.children.get(i)));
                      @ }
                      @*/
                    //@ ensures false;
                    public static boolean m() { return true; }
                }
                """
                ,"/tt/A.java:12: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:11:) in method m",33
                ,"/tt/A.java:11: verify: Associated declaration: /tt/A.java:12:",9
                );
    }

    @Test(timeout = 120000)
    public void testMethodRefInAnyMatchGetsVerdict() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    //@ ensures false;
                    static boolean f(java.util.Set<String> s) { return s.stream().anyMatch(String::isEmpty); }
                }
                """
                ,"/tt/A.java:4: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:3:) in method f",49
                ,"/tt/A.java:3: verify: Associated declaration: /tt/A.java:4:",9
                );
    }

    @Test(timeout = 120000)
    public void testQuantifierInModelBodyIsNotVacuous() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                public class A {
                    public final List<A> children;
                    public A(List<A> c) { children = c; }
                    /*@ public static model pure boolean ok(A n) {
                      @     return n != null && n.children != null
                      @         && (\\forall int i; 0 <= i && i < n.children.size(); ok(n.children.get(i)));
                      @ }
                      @*/
                    //@ requires n != null && n.children != null && n.children.size() == 0;
                    //@ ensures !ok(n);
                    public static void m(A n) { }
                }
                """
                ,"/tt/A.java:13: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:12:) in method m",24
                ,"/tt/A.java:12: verify: Associated declaration: /tt/A.java:13:",9
                );
    }

    @Test(timeout = 120000)
    public void testQuantifierInEnsuresFalseClause() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                public class A {
                    public final List<A> children;
                    public A(List<A> c) { children = c; }
                    /*@ public normal_behavior
                      @   ensures \\result <==> (n != null && n.children != null
                      @         && (\\forall int i; 0 <= i && i < n.children.size(); ok(n.children.get(i))));
                      @ public static model pure boolean ok(A n);
                      @*/
                    //@ ensures false;
                    public static boolean m() { return true; }
                }
                """
                ,"/tt/A.java:12: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:11:) in method m",33
                ,"/tt/A.java:11: verify: Associated declaration: /tt/A.java:12:",9
                );
    }
}
