package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3433: a pure or model method whose spec case declares old names (old T n = e;) must get
 *  its method axioms, so that a claim relying on the method's specification can be proved, and a false
 *  claim is reported. Each use of an old name in that spec case's clauses means \old(e); a later old
 *  clause may use an earlier name, each spec case keeps its own definition, and a quantifier variable of
 *  the same name as a variable in e does not capture it. String + in JML is modelled by String.concat,
 *  whose library spec uses old clauses. On the unfixed prover every method that relies on such a spec is
 *  refused (Not implemented for static checking: method axioms with old clauses), so every test fails. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3433 extends EscBase {

    /** A model pure static method's spec names the larger parameter with an old clause; an assert relying on that fact proves. */
    @Test(timeout = 120000)
    public void testParamsProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ public normal_behavior
                    //@   old int big = x > y ? x : y;
                    //@   ensures \\result == big;
                    //@ public model static pure int mx(int x, int y);

                    public void m() {
                        //@ assert mx(3, 5) == 5 && mx(9, 2) == 9;
                    }
                }
                """
                );
    }

    /** The same fact with a false claim: the assertion is reported, so the fact is real (not true) and the method is verified, not refused. */
    @Test(timeout = 120000)
    public void testParamsFalseFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ public normal_behavior
                    //@   old int big = x > y ? x : y;
                    //@   ensures \\result == big;
                    //@ public model static pure int mx(int x, int y);

                    public void m() {
                        //@ assert mx(3, 5) == 3;
                    }
                }
                """
                ,"/tt/A.java:10: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** The second old clause uses the first (the minimum of three parameters); a claim relying on both proves. */
    @Test(timeout = 120000)
    public void testChainedProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ public normal_behavior
                    //@   old int lo = x < y ? x : y;
                    //@   old int lo3 = lo < z ? lo : z;
                    //@   ensures \\result == lo3;
                    //@ public model static pure int min3(int x, int y, int z);

                    public void m() {
                        //@ assert min3(4, 2, 7) == 2 && min3(4, 6, 1) == 1 && min3(3, 6, 5) == 3;
                    }
                }
                """
                );
    }

    /** An old clause reads a field in a pure instance method's spec; a claim through it proves. */
    @Test(timeout = 120000)
    public void testFieldProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int k;

                    //@ public normal_behavior
                    //@   old int c = k > x ? k : x;
                    //@   ensures \\result == c;
                    //@ public model pure int g(int x);

                    //@ requires k == 9;
                    public void m() {
                        //@ assert g(4) == 9 && g(12) == 12;
                    }
                }
                """
                );
    }

    /** The field-reading fact with a false claim: the assertion is reported. */
    @Test(timeout = 120000)
    public void testFieldFalseFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int k;

                    //@ public normal_behavior
                    //@   old int c = k > x ? k : x;
                    //@   ensures \\result == c;
                    //@ public model pure int g(int x);

                    //@ requires k == 9;
                    public void m() {
                        //@ assert g(4) == 4;
                    }
                }
                """
                ,"/tt/A.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Two spec cases joined by also define the same old name differently under disjoint preconditions: claims in each case's range use that case's meaning and prove; a claim using the other case's meaning is reported. */
    @Test(timeout = 120000)
    public void testAlsoCasesKeepTheirOwnMeaning() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ public normal_behavior
                    //@   old int d = x;
                    //@   requires x >= 0;
                    //@   ensures \\result == d;
                    //@ also public normal_behavior
                    //@   old int d = 7;
                    //@   requires x < 0;
                    //@   ensures \\result == d;
                    //@ public model static pure int h(int x);

                    public void ok() {
                        //@ assert h(5) == 5 && h(-3) == 7;
                    }

                    public void wrong() {
                        //@ assert h(-3) == -3;
                    }
                }
                """
                ,"/tt/A.java:19: verify: The prover cannot establish an assertion (Assert) in method wrong",13
                );
    }

    /** The old expression reads the field k; the ensures uses the old name inside a quantifier binding its own k. With k == 5 the result is true only if the field is meant (fieldMeant proves) and false only if the bound variable is meant (boundMeant is reported). */
    @Test(timeout = 120000)
    public void testQuantifierDoesNotCaptureTheOldName() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public int k;

                    //@ public normal_behavior
                    //@   old int c = k;
                    //@   ensures \\result == (\\forall int k; 0 <= k && k < 2; c > k);
                    //@ public model pure boolean p();

                    //@ requires k == 5;
                    public void fieldMeant() {
                        //@ assert p();
                    }

                    //@ requires k == 5;
                    public void boundMeant() {
                        //@ assert !p();
                    }
                }
                """
                ,"/tt/A.java:8: warning: No term in this quantified expression can serve as an SMT trigger for k: it is used only in arithmetic, comparisons or logical operations, so the solver may not use the quantifier, or may instantiate it without end; consider stating the property with a model function or pure method",31
                ,"/tt/A.java:18: verify: The prover cannot establish an assertion (Assert) in method boundMeant",13
                );
    }

    /** An ordinary Java pure method (not model) with an old clause in its spec: the method proves, and an assert relying on its fact elsewhere proves. */
    @Test(timeout = 120000)
    public void testJavaPureMethodProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    //@ public normal_behavior
                    //@   old int big = x > y ? x : y;
                    //@   ensures \\result == big;
                    public /*@ pure @*/ int mx(int x, int y) { return x > y ? x : y; }

                    public void m() {
                        //@ assert mx(3, 5) == 5;
                    }
                }
                """
                );
    }

    /** String + in JML: the length of s + ss is the sum of the lengths. */
    @Test(timeout = 120000)
    public void testConcatLengthProves() {
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public void m(String s, String ss) {
                        //@ assume s.length() + ss.length() <= Integer.MAX_VALUE;
                        //@ assert (s + ss).length() == s.length() + ss.length();
                    }
                }
                """
                );
    }

    /** String + in JML with a false length claim: the assertion is reported. */
    @Test(timeout = 120000)
    public void testConcatLengthFalseFails() {
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public void m(String s, String ss) {
                        //@ assume s.length() + ss.length() <= Integer.MAX_VALUE;
                        //@ assert (s + ss).length() == s.length();
                    }
                }
                """
                ,"/tt/A.java:6: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** String + in JML with a null operand: null reads as "null", so the length is 4 + 2. */
    @Test(timeout = 120000)
    public void testConcatNullProves() {
        helpEsc("tt.A", """
                package tt;

                public class A {
                    public void m() {
                        /*@ nullable @*/ String t = null;
                        //@ assert (t + "ab").length() == 6;
                    }
                }
                """
                );
    }
}
