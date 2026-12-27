package org.jmlspecs.openjmltest.testsuites;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3324 case N18: a callee's quantified postcondition over an arithmetic index
 *  (get(\old(size) + i)) must be usable by the caller's identical clause. The twin states the same range
 *  with a bound k and index k and proves today; the control's callee gives no such fact and must be
 *  reported. A test marked RED-expected fails on the unfixed prover. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3324n extends EscBase {

    /** RED-expected: callee and caller both state the fact for index old(size) + i, i in [0, old children size). */
    @Test(timeout = 120000)
    public void testN18Proves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                import java.util.function.BiFunction;

                final class FN {
                    private final List<FN> children;
                    FN(List<FN> c) { children = c; }
                    /*@ strictly_pure @*/ public List<FN> getChildren() { return children; }
                }

                interface NodeHit<R, C> {
                    /*@ public behavior
                      @   assignable \\nothing;
                      @   ensures \\result == A.hitsHere(this, rule, node, inherited);
                      @   signals_only IllegalArgumentException, IllegalStateException;
                      @*/
                    /*@ pure @*/ boolean hits(/*@ nullable @*/ R rule, FN node, /*@ nullable @*/ C inherited);
                }

                record ND(FN node, int ruleIndex) {
                    /*@ normal_behavior
                      @   ensures this.node() == node && this.ruleIndex() == ruleIndex;
                      @*/
                    /*@ pure @*/ ND(FN node, int ruleIndex) { this.node = node; this.ruleIndex = ruleIndex; }
                    /*@ strictly_pure @*/ public FN node() { return node; }
                    /*@ strictly_pure @*/ public int ruleIndex() { return ruleIndex; }
                }

                final class A {
                    /*@ public static no_state model boolean hitsHere(nullable Object hit, nullable Object rule,
                      @                                            nullable FN node, nullable Object inherited);
                      @*/
                    /*@ public static spec_pure model nullable Object stepped(nullable Object step, nullable FN p, nullable Object c);
                      @*/

                    /*@ private behavior
                      @   assignable \\nothing;
                      @   ensures -1 <= \\result && \\result < rules.size();
                      @   ensures \\result >= 0 ==> (hitsHere(hit, rules.get(\\result), node, inherited)
                      @                && (\\forall int j; 0 <= j && j < \\result; !hitsHere(hit, rules.get(j), node, inherited)));
                      @   ensures \\result == -1 ==> (\\forall int j; 0 <= j && j < rules.size(); !hitsHere(hit, rules.get(j), node, inherited));
                      @   signals_only IllegalArgumentException, IllegalStateException;
                      @   signals (RuntimeException e) 0 < rules.size();
                      @*/
                    private static <R, C> int firstHitIndex(List<R> rules, NodeHit<R, C> hit, FN node, /*@ nullable @*/ C inherited) {
                        //@ maintaining 0 <= i && i <= rules.size() && (\\forall int j; 0 <= j && j < i; !hitsHere(hit, rules.get(j), node, inherited));
                        for (int i = 0; i < rules.size(); i++) {
                            if (hit.hits(rules.get(i), node, inherited)) {
                                return i;
                            }
                        }
                        return -1;
                    }

                    /*@ private normal_behavior
                      @   requires pendingNodes.size() == pendingContexts.size();
                      @   requires (Object) pendingNodes != (Object) pendingContexts;
                      @   requires pendingNodes != node.getChildren() && (Object) pendingContexts != (Object) node.getChildren();
                      @   assignable pendingNodes.objectState, pendingContexts.objectState;
                      @   ensures pendingNodes.size() == \\old(pendingNodes.size()) + \\old(node.getChildren().size());
                      @   ensures pendingContexts.size() == \\old(pendingContexts.size()) + \\old(node.getChildren().size());
                      @   ensures (\\forall int k; 0 <= k && k < \\old(pendingNodes.size());
                      @               pendingNodes.get(k) == \\old(pendingNodes.get(k))
                      @               && pendingContexts.get(k) == \\old(pendingContexts.get(k)));
                      @   ensures (\\forall int i; 0 <= i && i < \\old(node.getChildren().size());
                      @               pendingNodes.get(\\old(pendingNodes.size()) + i)
                      @                   == \\old(node.getChildren()).get(\\old(node.getChildren().size()) - 1 - i));
                      @   ensures (\\forall int i; 0 <= i && i < \\old(node.getChildren().size());
                      @               pendingContexts.get(\\old(pendingContexts.size()) + i) == stepped(step, node, inherited));
                      @*/
                    private static <C> void expandUndecided(FN node, /*@ nullable @*/ C inherited, BiFunction<FN, C, C> step,
                            List<FN> pendingNodes, List<C> pendingContexts) {
                        //@ assume false;
                    }

                    /*@ private behavior
                      @   requires pendingNodes.size() == pendingContexts.size();
                      @   requires (Object) decided != (Object) pendingNodes && (Object) decided != (Object) pendingContexts
                      @            && (Object) pendingNodes != (Object) pendingContexts;
                      @   requires (Object) decided != (Object) rules && (Object) pendingNodes != (Object) rules
                      @            && (Object) pendingContexts != (Object) rules;
                      @   requires pendingNodes != node.getChildren() && (Object) pendingContexts != (Object) node.getChildren()
                      @            && (Object) decided != (Object) node.getChildren();
                      @   requires !(\\exists int i; 0 <= i && i < rules.size(); hitsHere(hit, rules.get(i), node, inherited));
                      @   assignable decided.objectState, pendingNodes.objectState, pendingContexts.objectState;
                      @   ensures (\\forall int i; 0 <= i && i < \\old(node.getChildren().size());
                      @                       pendingContexts.get(\\old(pendingContexts.size()) + i)
                      @                           == stepped(step, node, inherited));
                      @   signals_only IllegalArgumentException, IllegalStateException;
                      @*/
                    private static <R, C> void visitNode(FN node, /*@ nullable @*/ C inherited, List<R> rules, NodeHit<R, C> hit, BiFunction<FN, C, C> step, List<ND> decided, List<FN> pendingNodes, List<C> pendingContexts) {
                        expandUndecided(node, inherited, step, pendingNodes, pendingContexts);
                    }
                }
                """
                );
    }

    /** Twin of N18: the same range stated with a bound k and index k; proves. */
    @Test(timeout = 120000)
    public void testNBProves() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                import java.util.function.BiFunction;

                final class FN {
                    private final List<FN> children;
                    FN(List<FN> c) { children = c; }
                    /*@ strictly_pure @*/ public List<FN> getChildren() { return children; }
                }

                interface NodeHit<R, C> {
                    /*@ public behavior
                      @   assignable \\nothing;
                      @   ensures \\result == A.hitsHere(this, rule, node, inherited);
                      @   signals_only IllegalArgumentException, IllegalStateException;
                      @*/
                    /*@ pure @*/ boolean hits(/*@ nullable @*/ R rule, FN node, /*@ nullable @*/ C inherited);
                }

                record ND(FN node, int ruleIndex) {
                    /*@ normal_behavior
                      @   ensures this.node() == node && this.ruleIndex() == ruleIndex;
                      @*/
                    /*@ pure @*/ ND(FN node, int ruleIndex) { this.node = node; this.ruleIndex = ruleIndex; }
                    /*@ strictly_pure @*/ public FN node() { return node; }
                    /*@ strictly_pure @*/ public int ruleIndex() { return ruleIndex; }
                }

                final class A {
                    /*@ public static no_state model boolean hitsHere(nullable Object hit, nullable Object rule,
                      @                                            nullable FN node, nullable Object inherited);
                      @*/
                    /*@ public static spec_pure model nullable Object stepped(nullable Object step, nullable FN p, nullable Object c);
                      @*/

                    /*@ private behavior
                      @   assignable \\nothing;
                      @   ensures -1 <= \\result && \\result < rules.size();
                      @   ensures \\result >= 0 ==> (hitsHere(hit, rules.get(\\result), node, inherited)
                      @                && (\\forall int j; 0 <= j && j < \\result; !hitsHere(hit, rules.get(j), node, inherited)));
                      @   ensures \\result == -1 ==> (\\forall int j; 0 <= j && j < rules.size(); !hitsHere(hit, rules.get(j), node, inherited));
                      @   signals_only IllegalArgumentException, IllegalStateException;
                      @   signals (RuntimeException e) 0 < rules.size();
                      @*/
                    private static <R, C> int firstHitIndex(List<R> rules, NodeHit<R, C> hit, FN node, /*@ nullable @*/ C inherited) {
                        //@ maintaining 0 <= i && i <= rules.size() && (\\forall int j; 0 <= j && j < i; !hitsHere(hit, rules.get(j), node, inherited));
                        for (int i = 0; i < rules.size(); i++) {
                            if (hit.hits(rules.get(i), node, inherited)) {
                                return i;
                            }
                        }
                        return -1;
                    }

                    /*@ private normal_behavior
                      @   requires pendingNodes.size() == pendingContexts.size();
                      @   requires (Object) pendingNodes != (Object) pendingContexts;
                      @   requires pendingNodes != node.getChildren() && (Object) pendingContexts != (Object) node.getChildren();
                      @   assignable pendingNodes.objectState, pendingContexts.objectState;
                      @   ensures pendingNodes.size() == \\old(pendingNodes.size()) + \\old(node.getChildren().size());
                      @   ensures pendingContexts.size() == \\old(pendingContexts.size()) + \\old(node.getChildren().size());
                      @   ensures (\\forall int k; 0 <= k && k < \\old(pendingNodes.size());
                      @               pendingNodes.get(k) == \\old(pendingNodes.get(k))
                      @               && pendingContexts.get(k) == \\old(pendingContexts.get(k)));
                      @   ensures (\\forall int i; 0 <= i && i < \\old(node.getChildren().size());
                      @               pendingNodes.get(\\old(pendingNodes.size()) + i)
                      @                   == \\old(node.getChildren()).get(\\old(node.getChildren().size()) - 1 - i));
                      @   ensures (\\forall int k; \\old(pendingContexts.size()) <= k && k < \\old(pendingContexts.size()) + \\old(node.getChildren().size());
                      @               pendingContexts.get(k) == stepped(step, node, inherited));
                      @*/
                    private static <C> void expandUndecided(FN node, /*@ nullable @*/ C inherited, BiFunction<FN, C, C> step,
                            List<FN> pendingNodes, List<C> pendingContexts) {
                        //@ assume false;
                    }

                    /*@ private behavior
                      @   requires pendingNodes.size() == pendingContexts.size();
                      @   requires (Object) decided != (Object) pendingNodes && (Object) decided != (Object) pendingContexts
                      @            && (Object) pendingNodes != (Object) pendingContexts;
                      @   requires (Object) decided != (Object) rules && (Object) pendingNodes != (Object) rules
                      @            && (Object) pendingContexts != (Object) rules;
                      @   requires pendingNodes != node.getChildren() && (Object) pendingContexts != (Object) node.getChildren()
                      @            && (Object) decided != (Object) node.getChildren();
                      @   requires !(\\exists int i; 0 <= i && i < rules.size(); hitsHere(hit, rules.get(i), node, inherited));
                      @   assignable decided.objectState, pendingNodes.objectState, pendingContexts.objectState;
                      @   ensures (\\forall int k; \\old(pendingContexts.size()) <= k && k < \\old(pendingContexts.size()) + \\old(node.getChildren().size());
                      @                       pendingContexts.get(k)
                      @                           == stepped(step, node, inherited));
                      @   signals_only IllegalArgumentException, IllegalStateException;
                      @*/
                    private static <R, C> void visitNode(FN node, /*@ nullable @*/ C inherited, List<R> rules, NodeHit<R, C> hit, BiFunction<FN, C, C> step, List<ND> decided, List<FN> pendingNodes, List<C> pendingContexts) {
                        expandUndecided(node, inherited, step, pendingNodes, pendingContexts);
                    }
                }
                """
                );
    }

    /** Control: N18 whose callee does not give the fact; the caller's clause must be reported. */
    @Test(timeout = 120000)
    public void testN18noCalleeFactFails() {
        addOptions("--no-smt-strings");
        helpEsc("tt.A", """
                package tt;
                import java.util.List;
                import java.util.function.BiFunction;

                final class FN {
                    private final List<FN> children;
                    FN(List<FN> c) { children = c; }
                    /*@ strictly_pure @*/ public List<FN> getChildren() { return children; }
                }

                interface NodeHit<R, C> {
                    /*@ public behavior
                      @   assignable \\nothing;
                      @   ensures \\result == A.hitsHere(this, rule, node, inherited);
                      @   signals_only IllegalArgumentException, IllegalStateException;
                      @*/
                    /*@ pure @*/ boolean hits(/*@ nullable @*/ R rule, FN node, /*@ nullable @*/ C inherited);
                }

                record ND(FN node, int ruleIndex) {
                    /*@ normal_behavior
                      @   ensures this.node() == node && this.ruleIndex() == ruleIndex;
                      @*/
                    /*@ pure @*/ ND(FN node, int ruleIndex) { this.node = node; this.ruleIndex = ruleIndex; }
                    /*@ strictly_pure @*/ public FN node() { return node; }
                    /*@ strictly_pure @*/ public int ruleIndex() { return ruleIndex; }
                }

                final class A {
                    /*@ public static no_state model boolean hitsHere(nullable Object hit, nullable Object rule,
                      @                                            nullable FN node, nullable Object inherited);
                      @*/
                    /*@ public static spec_pure model nullable Object stepped(nullable Object step, nullable FN p, nullable Object c);
                      @*/

                    /*@ private behavior
                      @   assignable \\nothing;
                      @   ensures -1 <= \\result && \\result < rules.size();
                      @   ensures \\result >= 0 ==> (hitsHere(hit, rules.get(\\result), node, inherited)
                      @                && (\\forall int j; 0 <= j && j < \\result; !hitsHere(hit, rules.get(j), node, inherited)));
                      @   ensures \\result == -1 ==> (\\forall int j; 0 <= j && j < rules.size(); !hitsHere(hit, rules.get(j), node, inherited));
                      @   signals_only IllegalArgumentException, IllegalStateException;
                      @   signals (RuntimeException e) 0 < rules.size();
                      @*/
                    private static <R, C> int firstHitIndex(List<R> rules, NodeHit<R, C> hit, FN node, /*@ nullable @*/ C inherited) {
                        //@ maintaining 0 <= i && i <= rules.size() && (\\forall int j; 0 <= j && j < i; !hitsHere(hit, rules.get(j), node, inherited));
                        for (int i = 0; i < rules.size(); i++) {
                            if (hit.hits(rules.get(i), node, inherited)) {
                                return i;
                            }
                        }
                        return -1;
                    }

                    /*@ private normal_behavior
                      @   requires pendingNodes.size() == pendingContexts.size();
                      @   requires (Object) pendingNodes != (Object) pendingContexts;
                      @   requires pendingNodes != node.getChildren() && (Object) pendingContexts != (Object) node.getChildren();
                      @   assignable pendingNodes.objectState, pendingContexts.objectState;
                      @   ensures pendingNodes.size() == \\old(pendingNodes.size()) + \\old(node.getChildren().size());
                      @   ensures pendingContexts.size() == \\old(pendingContexts.size()) + \\old(node.getChildren().size());
                      @   ensures (\\forall int k; 0 <= k && k < \\old(pendingNodes.size());
                      @               pendingNodes.get(k) == \\old(pendingNodes.get(k))
                      @               && pendingContexts.get(k) == \\old(pendingContexts.get(k)));
                      @   ensures (\\forall int i; 0 <= i && i < \\old(node.getChildren().size());
                      @               pendingNodes.get(\\old(pendingNodes.size()) + i)
                      @                   == \\old(node.getChildren()).get(\\old(node.getChildren().size()) - 1 - i));

                      @*/
                    private static <C> void expandUndecided(FN node, /*@ nullable @*/ C inherited, BiFunction<FN, C, C> step,
                            List<FN> pendingNodes, List<C> pendingContexts) {
                        //@ assume false;
                    }

                    /*@ private behavior
                      @   requires pendingNodes.size() == pendingContexts.size();
                      @   requires (Object) decided != (Object) pendingNodes && (Object) decided != (Object) pendingContexts
                      @            && (Object) pendingNodes != (Object) pendingContexts;
                      @   requires (Object) decided != (Object) rules && (Object) pendingNodes != (Object) rules
                      @            && (Object) pendingContexts != (Object) rules;
                      @   requires pendingNodes != node.getChildren() && (Object) pendingContexts != (Object) node.getChildren()
                      @            && (Object) decided != (Object) node.getChildren();
                      @   requires !(\\exists int i; 0 <= i && i < rules.size(); hitsHere(hit, rules.get(i), node, inherited));
                      @   assignable decided.objectState, pendingNodes.objectState, pendingContexts.objectState;
                      @   ensures (\\forall int i; 0 <= i && i < \\old(node.getChildren().size());
                      @                       pendingContexts.get(\\old(pendingContexts.size()) + i)
                      @                           == stepped(step, node, inherited));
                      @   signals_only IllegalArgumentException, IllegalStateException;
                      @*/
                    private static <R, C> void visitNode(FN node, /*@ nullable @*/ C inherited, List<R> rules, NodeHit<R, C> hit, BiFunction<FN, C, C> step, List<ND> decided, List<FN> pendingNodes, List<C> pendingContexts) {
                        expandUndecided(node, inherited, step, pendingNodes, pendingContexts);
                    }
                }
                """
                ,"/tt/A.java:90: verify: The prover cannot establish an assertion (Postcondition: /tt/A.java:85:) in method <R,C>visitNode",32
                ,"/tt/A.java:85: verify: Associated declaration: /tt/A.java:90:",11
                );
    }
}
