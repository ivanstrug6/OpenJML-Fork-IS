package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3356: library specs must not make a path through List.add(null) vacuous
 *  (seq.append took only non-null elements), and String concatenation must behave as the
 *  String.valueOf call it stands for: a long proves, an Object concatenation reports the exception
 *  its toString may throw and proves where toString cannot throw (a null operand). */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3356 extends EscBase {

    @Test(timeout = 120000)
    public void testStringConcatLongProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    /*@ public normal_behavior
                      @   ensures \\result != null;
                      @*/
                    public static String m(long n) {
                        return "n=" + n;
                    }
                }
                """
                );
    }

    @Test(timeout = 120000)
    public void testStringConcatObjectWithThrowingToStringReportsException() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    public static class T {
                        //@ also public exceptional_behavior
                        //@   signals_only RuntimeException;
                        public String toString() { throw new RuntimeException(); }
                    }
                    /*@ public normal_behavior
                      @   requires o != null;
                      @   ensures \\result != null;
                      @*/
                    public static String m(T o) {
                        return "o=" + o;
                    }
                }
                """
                ,"/tt/A.java:6: verify: The prover cannot establish an assertion (ExceptionalPostcondition: $SPECS/java/lang/Object.jml:209:) in method toString",36
                ,"$SPECS/java/lang/Object.jml:209: verify: Associated declaration: /tt/A.java:6:",22
                ,"/tt/A.java:13: verify: The prover cannot establish an assertion (ExceptionalPostcondition: /tt/A.java:8:) in method m",21
                ,"/tt/A.java:8: verify: Associated declaration: /tt/A.java:13:",16
                );
    }

    @Test(timeout = 120000)
    public void testStringConcatNullObjectProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    /*@ public normal_behavior
                      @   requires o == null;
                      @   ensures \\result != null;
                      @*/
                    public static String m(/*@ nullable */ Object o) {
                        return "o=" + o;
                    }
                }
                """
                );
    }

    @Test
    public void testControlAddNonNullFalseClauseFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    //@ requires list != null && x != null;
                    public static void m(java.util.List<Object> list, Object x) {
                        list.add(x);
                        //@ assert list.size() == 0;
                    }
                }
                """
                ,"/tt/A.java:6: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }
}
