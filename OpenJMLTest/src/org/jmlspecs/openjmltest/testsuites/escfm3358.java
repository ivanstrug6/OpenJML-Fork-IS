package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3358 (and 3324 case T8): a fact about a heap object that is known at an early return
 *  must still be known where the method's postcondition is checked. Each twin differs from its failing
 *  case only in the order or number of exits. A test marked RED-expected fails on the unfixed prover. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3358 extends EscBase {

    /** RED-expected: an early return of a list that got add(s), then a fresh empty list; s is non-null, so the result has no null element. */
    @Test(timeout = 120000)
    public void testTprobeProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.ArrayList;
                import java.util.List;

                public class A {
                    /*@ private behavior ensures !\\result.contains(null); ensures \\fresh(\\result); @*/
                    List<String> tprobe(String s, boolean b) { if (b) { List<String> l = new ArrayList<>(); l.add(s); return l; } return new ArrayList<>(); }
                }
                """
                );
    }

    /** Twin of tprobe: the same two exits in the other order; proves. */
    @Test(timeout = 120000)
    public void testSwProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.ArrayList;
                import java.util.List;

                public class A {
                    /*@ private behavior ensures !\\result.contains(null); ensures \\fresh(\\result); @*/
                    List<String> sw(String s, boolean b) { if (!b) { return new ArrayList<>(); } List<String> l = new ArrayList<>(); l.add(s); return l; }
                }
                """
                );
    }

    /** Control: the early return gives back the argument m, which is not required to be free of null; the clause does not hold and must be reported at that return. */
    @Test(timeout = 120000)
    public void testMbadFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.ArrayList;
                import java.util.List;

                public class A {
                    /*@ private behavior ensures !\\result.contains(null); @*/
                    List<String> mbad(List<String> m, boolean b) { if (b) { return m; } return new ArrayList<>(); }
                }
                """
                ,"/tt/A.java:7: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:6:) in method mbad",61
                ,"/tt/A.java:6: verify: Associated declaration: /tt/A.java:7:",26
                );
    }

    /** Control: as j3 (early return of a list built with add(s), else return the argument m) but m is not required to be free of null; the clause does not hold and must be reported. */
    @Test(timeout = 120000)
    public void testJ3noReqFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.ArrayList;
                import java.util.List;

                public class A {
                    /*@ private behavior ensures !\\result.contains(null); @*/
                    List<String> j3noreq(String s, boolean b, List<String> m) { if (b) { List<String> l = new ArrayList<>(); l.add(s); return l; } return m; }
                }
                """
                ,"/tt/A.java:7: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:6:) in method j3noreq",132
                ,"/tt/A.java:6: verify: Associated declaration: /tt/A.java:7:",26
                );
    }

    /** RED-expected (3324 T8): early return before p.add(n); the elements of d are unchanged because only p changes and d != p. */
    @Test(timeout = 120000)
    public void testT8Proves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;

                final class FN { }
                record ND(FN node, int ruleIndex) { }
                public class A {
                    /*@ private normal_behavior
                      @   requires (Object) d != (Object) p;
                      @   assignable d.*, p.*;
                      @   ensures (\\forall int k; 0 <= k && k < \\old(d.size()); d.get(k) == \\old(d.get(k)));
                      @*/
                    private static void t8(List<ND> d, List<FN> p, FN n, int i) {
                        if (i < 0) {
                            return;
                        }
                        p.add(n);
                    }
                }
                """
                );
    }

    /** Twin of t8: the single-exit form of the same method; proves. */
    @Test(timeout = 120000)
    public void testT8sProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;

                final class FN { }
                record ND(FN node, int ruleIndex) { }
                public class A {
                    /*@ private normal_behavior
                      @   requires (Object) d != (Object) p;
                      @   assignable d.*, p.*;
                      @   ensures (\\forall int k; 0 <= k && k < \\old(d.size()); d.get(k) == \\old(d.get(k)));
                      @*/
                    private static void t8s(List<ND> d, List<FN> p, FN n, int i) {
                        if (i >= 0) {
                            p.add(n);
                        }
                    }
                }
                """
                );
    }
}
