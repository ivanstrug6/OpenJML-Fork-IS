package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3053: verifying a method whose parameter type carries a static invariant using the
 *  lock-ordering operator used to end the file with an internal error (NullPointerException in
 *  addPreCondition) and no verdict. The prover must give a verdict. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3053 extends EscBase {

    @Test(timeout = 120000)
    public void test3053NoInternalError() {
        expectedExit = 1;
        addOptions("--no-smt-strings");
        helpEsc2("Main", """
                public class Main {
                    //@ requires x != null;
                    //@ ensures false;
                    public int m(Inv x) {
                        return x.get();
                    }
                }
                """,
                "Inv", """
                public class Inv {
                    public static final Object A = new Object();
                    public static final Object B = new Object();
                    //@ public static invariant A <# B;

                    public int v;

                    //@ public normal_behavior
                    //@   ensures \\result == v;
                    public /*@ pure @*/ int get() { return v; }
                }
                """
                ,"/Inv.java:4: warning: Use a static_initializer clause to specify the values of static final fields: Inv.A (translating Main.m(Inv))",33
                ,"/Inv.java:3: warning: Use a static_initializer clause to specify the values of static final fields: Inv.B (translating Main.m(Inv))",32
                ,"/Inv.java:4: error: The verifier cannot check this method: Not implemented for static checking: invariant clause containing Lock ordering operations",35
                ,"/Inv.java:4: warning: Use a static_initializer clause to specify the values of static final fields: Inv.A (translating Inv.Inv())",33
                ,"/Inv.java:3: warning: Use a static_initializer clause to specify the values of static final fields: Inv.B (translating Inv.Inv())",32
                ,"/Inv.java:4: warning: Use a static_initializer clause to specify the values of static final fields: Inv.A (translating Inv.get())",33
                ,"/Inv.java:3: warning: Use a static_initializer clause to specify the values of static final fields: Inv.B (translating Inv.get())",32
                ,"/Inv.java:4: error: The verifier cannot check this method: Not implemented for static checking: invariant clause containing Lock ordering operations",35
                ,"/Inv.java:4: error: The verifier cannot check this method: Not implemented for static checking: invariant clause containing Lock ordering operations",35
                );
    }

    @Test(timeout = 120000)
    public void test3053Control() {
        addOptions("--no-smt-strings");
        helpEsc2("Main", """
                public class Main {
                    //@ requires x != null;
                    //@ ensures false;
                    public int m(Inv x) {
                        return x.get();
                    }
                }
                """,
                "Inv", """
                public class Inv {
                    public int v;

                    //@ public normal_behavior
                    //@   ensures \\result == v;
                    public /*@ pure @*/ int get() { return v; }
                }
                """
                ,"/Main.java:5: verify: The prover cannot establish an assertion (Postcondition: /Main.java:3:) in method m",9
                ,"/Main.java:3: verify: Associated declaration: /Main.java:5:",9
                );
    }
}
