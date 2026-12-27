package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3442: a method that returns early from inside a loop must be held to its postcondition at that
 *  return with the facts that are true there: the loop invariant over the prefix and the branch condition that
 *  led to the return. The shape is FinModel's Preconditions.blank: a loop over a sequence, an invariant saying
 *  every element before the index has a property, an early "return false" at the first element without it, and
 *  "return true" after the loop; the postcondition says the result is true exactly when every element has the
 *  property. Each test pairs a true claim, which must prove, with its false twin, which returns true at an element
 *  without the property and must be reported at that return; so a test that passes because nothing is checked is
 *  visible. The first two tests use a String and Character.isWhitespace, the last an int[] and "equals zero", to
 *  tell whether a defect belongs to strings or to the early return itself. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3442 extends EscBase {

    /** blank returns false at the first non-whitespace character s.charAt(i): there i is in range, so the
     *  quantifier is false and the result false is right; after the loop the invariant covers the whole string
     *  and the result true is right; so blank proves. blankF returns true at that character, which is wrong for
     *  s = "a", and its postcondition is reported at that return. */
    @Test(timeout = 120000)
    public void testBlankEarlyReturnInLoop() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    /*@ public normal_behavior
                      @   ensures \\result <==> (s == null || (\\forall int i; 0 <= i && i < s.length(); Character.isWhitespace(s.charAt(i))));
                      @*/
                    public static /*@ pure @*/ boolean blank(/*@ nullable @*/ String s) {
                        if (s == null) {
                            return true;
                        }
                        //@ maintaining 0 <= i && i <= s.length() && (\\forall int j; 0 <= j && j < i; Character.isWhitespace(s.charAt(j)));
                        //@ decreasing s.length() - i;
                        for (int i = 0; i < s.length(); i++) {
                            if (!Character.isWhitespace(s.charAt(i))) {
                                return false;
                            }
                        }
                        return true;
                    }

                    /*@ public normal_behavior
                      @   ensures \\result <==> (s == null || (\\forall int i; 0 <= i && i < s.length(); Character.isWhitespace(s.charAt(i))));
                      @*/
                    public static /*@ pure @*/ boolean blankF(/*@ nullable @*/ String s) {
                        if (s == null) {
                            return true;
                        }
                        //@ maintaining 0 <= i && i <= s.length() && (\\forall int j; 0 <= j && j < i; Character.isWhitespace(s.charAt(j)));
                        //@ decreasing s.length() - i;
                        for (int i = 0; i < s.length(); i++) {
                            if (!Character.isWhitespace(s.charAt(i))) {
                                return true;
                            }
                        }
                        return true;
                    }
                }
                """
                ,"/tt/A.java:32: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:22:) in method blankF",17
                ,"/tt/A.java:22: verify: Associated declaration: /tt/A.java:32:",11
                );
    }

    /** As the first test, with blankT in place of blank: blankT asserts the witness (i in range, s.charAt(i) not
     *  whitespace) just before "return false", which is the branch condition itself; the assertion and the
     *  postcondition at that return both hold, so blankT proves. blankF is reported as in the first test. */
    @Test(timeout = 120000)
    public void testBlankWitnessAssertedBeforeEarlyReturn() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    /*@ public normal_behavior
                      @   ensures \\result <==> (s == null || (\\forall int i; 0 <= i && i < s.length(); Character.isWhitespace(s.charAt(i))));
                      @*/
                    public static /*@ pure @*/ boolean blankT(/*@ nullable @*/ String s) {
                        if (s == null) {
                            return true;
                        }
                        //@ maintaining 0 <= i && i <= s.length() && (\\forall int j; 0 <= j && j < i; Character.isWhitespace(s.charAt(j)));
                        //@ decreasing s.length() - i;
                        for (int i = 0; i < s.length(); i++) {
                            if (!Character.isWhitespace(s.charAt(i))) {
                                //@ assert 0 <= i && i < s.length() && !Character.isWhitespace(s.charAt(i));
                                return false;
                            }
                        }
                        return true;
                    }

                    /*@ public normal_behavior
                      @   ensures \\result <==> (s == null || (\\forall int i; 0 <= i && i < s.length(); Character.isWhitespace(s.charAt(i))));
                      @*/
                    public static /*@ pure @*/ boolean blankF(/*@ nullable @*/ String s) {
                        if (s == null) {
                            return true;
                        }
                        //@ maintaining 0 <= i && i <= s.length() && (\\forall int j; 0 <= j && j < i; Character.isWhitespace(s.charAt(j)));
                        //@ decreasing s.length() - i;
                        for (int i = 0; i < s.length(); i++) {
                            if (!Character.isWhitespace(s.charAt(i))) {
                                return true;
                            }
                        }
                        return true;
                    }
                }
                """
                ,"/tt/A.java:33: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:23:) in method blankF",17
                ,"/tt/A.java:23: verify: Associated declaration: /tt/A.java:33:",11
                );
    }

    /** The same shape over an int[]: allZero returns false at the first nonzero a[i], where i is in range, so the
     *  quantifier is false and the result false is right; after the loop the invariant covers the whole array and
     *  the result true is right; so allZero proves. allZeroF returns true at that element, which is wrong for
     *  a = {1}, and its postcondition is reported at that return. */
    @Test(timeout = 120000)
    public void testIntArrayEarlyReturnInLoop() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;

                public class A {
                    /*@ public normal_behavior
                      @   ensures \\result <==> (a == null || (\\forall int i; 0 <= i && i < a.length; a[i] == 0));
                      @*/
                    public static /*@ pure @*/ boolean allZero(int /*@ nullable @*/ [] a) {
                        if (a == null) {
                            return true;
                        }
                        //@ maintaining 0 <= i && i <= a.length && (\\forall int j; 0 <= j && j < i; a[j] == 0);
                        //@ decreasing a.length - i;
                        for (int i = 0; i < a.length; i++) {
                            if (a[i] != 0) {
                                return false;
                            }
                        }
                        return true;
                    }

                    /*@ public normal_behavior
                      @   ensures \\result <==> (a == null || (\\forall int i; 0 <= i && i < a.length; a[i] == 0));
                      @*/
                    public static /*@ pure @*/ boolean allZeroF(int /*@ nullable @*/ [] a) {
                        if (a == null) {
                            return true;
                        }
                        //@ maintaining 0 <= i && i <= a.length && (\\forall int j; 0 <= j && j < i; a[j] == 0);
                        //@ decreasing a.length - i;
                        for (int i = 0; i < a.length; i++) {
                            if (a[i] != 0) {
                                return true;
                            }
                        }
                        return true;
                    }
                }
                """
                ,"/tt/A.java:32: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:22:) in method allZeroF",17
                ,"/tt/A.java:22: verify: Associated declaration: /tt/A.java:32:",11
                );
    }
}
