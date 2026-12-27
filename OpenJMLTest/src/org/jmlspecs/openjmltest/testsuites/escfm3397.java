package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3397: a method proved in bit-vector arithmetic mode (bit operator, computed shift,
 *  float/double bit patterns) that also reaches a java.util.Map contract used to abort its proof
 *  script (domain sort (_ BitVec 32) and parameter Int do not match) and get no verdict. The prover
 *  must give a verdict. The expectations of tests 1-4 are unconfirmed: not yet observed on a fixed prover. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3397 extends EscBase {

    /** Test 1 (unconfirmed): computed shift plus Map.get with String keys; the false clause is reported. */
    @Test
    public void testShiftAndMapGetGetsVerdict() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    private final /*@ spec_public @*/ java.util.Map<String,Integer> m;
                    public A(java.util.Map<String,Integer> mm) { m = mm; }
                    //@ requires k != null;
                    //@ ensures \\result == (m.get(k) != null);
                    //@ ensures false;
                    //@ requires 0 <= s && s < 32;
                    public /*@ pure @*/ boolean has(String k, int s) { int x = 1 << s; return m.get(k) != null; }
                }
                """
                ,"/tt/A.java:9: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:7:) in method has",72
                ,"/tt/A.java:7: verify: Associated declaration: /tt/A.java:9:",9
                );
    }

    /** Test 2 (unconfirmed): as test 1 with Integer keys. */
    @Test
    public void testIntegerKeyShiftAndMapGetGetsVerdict() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    private final /*@ spec_public @*/ java.util.Map<Integer,Integer> m;
                    public A(java.util.Map<Integer,Integer> mm) { m = mm; }
                    //@ requires k != null;
                    //@ ensures \\result == (m.get(k) != null);
                    //@ ensures false;
                    //@ requires 0 <= s && s < 32;
                    public /*@ pure @*/ boolean has(Integer k, int s) { int x = 1 << s; return m.get(k) != null; }
                }
                """
                ,"/tt/A.java:9: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:7:) in method has",73
                ,"/tt/A.java:7: verify: Associated declaration: /tt/A.java:9:",9
                );
    }

    /** Test 3 (unconfirmed): the ISSUE one-liner shape, a bit operator plus new HashMap; the false clause is reported. */
    @Test
    public void testBitOrAndNewHashMapGetsVerdict() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    //@ ensures false;
                    static int f(long a, long b) { long x = a | b; java.util.Map<Long,String> m = new java.util.HashMap<>(); return m.size() + (int) x; }
                }
                """
                ,"/tt/A.java:4: verify: The prover cannot establish an assertion (ArithmeticCastRange) in method f",128
                ,"/tt/A.java:4: verify: The prover cannot establish an assertion (ArithmeticCastRange) in method f",128
                ,"/tt/A.java:4: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:3:) in method f",110
                ,"/tt/A.java:3: verify: Associated declaration: /tt/A.java:4:",9
                );
    }

    /** Test 4 (unconfirmed): the true clause is proved in bit-vector mode, so the map facts are usable there. */
    @Test
    public void testShiftAndMapGetProvesTrueClause() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    private final /*@ spec_public @*/ java.util.Map<String,Integer> m;
                    public A(java.util.Map<String,Integer> mm) { m = mm; }
                    //@ requires k != null;
                    //@ ensures \\result == (m.get(k) != null);
                    //@ requires 0 <= s && s < 32;
                    public /*@ pure @*/ boolean has(String k, int s) { int x = 1 << s; return m.get(k) != null; }
                }
                """
                );
    }

    /** Test 5, control: the same shape without the shift and with a false clause; passes on the unfixed prover. */
    @Test
    public void testMapGetWithoutShiftFalseClause() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                public class A {
                    private final /*@ spec_public @*/ java.util.Map<String,Integer> m;
                    public A(java.util.Map<String,Integer> mm) { m = mm; }
                    //@ requires k != null;
                    //@ ensures \\result == (m.get(k) != null);
                    //@ ensures false;
                    public /*@ pure @*/ boolean has(String k, int s) { return m.get(k) != null; }
                }
                """
                ,"/tt/A.java:8: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:7:) in method has",56
                ,"/tt/A.java:7: verify: Associated declaration: /tt/A.java:8:",9
                );
    }
}
