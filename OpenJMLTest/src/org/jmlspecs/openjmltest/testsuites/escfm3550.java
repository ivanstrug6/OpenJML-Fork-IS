package org.jmlspecs.openjmltest.testsuites;

import java.util.Collection;

import org.jmlspecs.openjmltest.EscBase;
import org.junit.*;
import org.junit.runner.RunWith;
import org.junit.runners.Parameterized;
import org.junit.runners.Parameterized.Parameters;
import org.openjml.runners.ParameterizedWithNames;

/** FinModel ISSUE-3550: the prover proves nothing that depends on Object.toString() returning
 *  modelString or on it not throwing. The tests whose result is a warning must warn; the two
 *  controls are not vacuous because the same source with a different claim warns on every build. */
@org.junit.FixMethodOrder(org.junit.runners.MethodSorters.NAME_ASCENDING)
@RunWith(ParameterizedWithNames.class)
public class escfm3550 extends EscBase {

    /** new AssertionError(Object) may throw when the argument's toString() throws, so the catch is reachable. */
    @Test(timeout = 120000)
    public void testAssertionErrorObjectThrowingToString() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class T {
                        @Override
                        public String toString() { throw new RuntimeException(); }
                    }
                    public void m() {
                        try {
                            AssertionError a = new AssertionError((Object) new T());
                        } catch (RuntimeException ex) {
                            //@ check false;
                        }
                    }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (ExceptionalPostcondition: $SPECS/java/lang/Object.jml:209:) in method toString",36
                ,"$SPECS/java/lang/Object.jml:209: verify: Associated declaration: /tt/TestJava.java:5:",22
                ,"/tt/TestJava.java:11: verify: The prover cannot establish an assertion (Assert) in method m",17
                );
    }

    /** A Throwable built with a cause has the cause's modelString as its message only when the cause's toString() is modeled. */
    @Test(timeout = 120000)
    public void testThrowableMessageToStringDiffers() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class E extends RuntimeException {
                        //@ public represents modelString = "x".chars;
                        public E(String m) { super(m); }
                        @Override
                        public String toString() { return "y"; }
                    }
                    public void m() {
                        E e = new E("m");
                        Throwable t = new Throwable(e);
                        String s = t.getMessage();
                        //@ check s != null && s.chars == e.modelString;
                    }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (Postcondition: $SPECS/java/lang/Object.jml:210:) in method toString",36
                ,"$SPECS/java/lang/Object.jml:210: verify: Associated declaration: /tt/TestJava.java:7:",11
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** A cause whose class opts out of toString modeling (toStringModeled = false) gives its Throwable no message equal to modelString. */
    @Test(timeout = 120000)
    public void testThrowableMessageOptOut() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class E extends RuntimeException {
                        //@ public represents toStringModeled = false;
                        //@ public represents modelString = "x".chars;
                        public E(String m) { super(m); }
                        @Override
                        public String toString() { return "y"; }
                    }
                    public void m() {
                        E e = new E("m");
                        Throwable t = new Throwable(e);
                        String s = t.getMessage();
                        //@ check s != null && s.chars == e.modelString;
                    }
                }
                """
                ,"/tt/TestJava.java:14: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Control: String.valueOf(Object) may throw when toString() throws, so the catch is reachable. */
    @Test(timeout = 120000)
    public void testValueOfThrowingToStringControl() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class T {
                        @Override
                        public String toString() { throw new RuntimeException(); }
                    }
                    public void m() {
                        try {
                            String s = String.valueOf((Object) new T());
                        } catch (RuntimeException ex) {
                            //@ check false;
                        }
                    }
                }
                """
                ,"/tt/TestJava.java:5: verify: The prover cannot establish an assertion (ExceptionalPostcondition: $SPECS/java/lang/Object.jml:209:) in method toString",36
                ,"$SPECS/java/lang/Object.jml:209: verify: Associated declaration: /tt/TestJava.java:5:",22
                ,"/tt/TestJava.java:11: verify: The prover cannot establish an assertion (Assert) in method m",17
                );
    }

    /** Objects.toString(Object) equals the argument's modelString only when the argument's toString() is modeled. */
    @Test(timeout = 120000)
    public void testObjectsToStringOptOut() {
        helpEsc("tt.TestJava", """
                package tt;
                import java.util.Objects;
                public class TestJava {
                    static final class E {
                        //@ public represents toStringModeled = false;
                        //@ public represents modelString = "x".chars;
                        public E() {}
                        @Override
                        public String toString() { return "y"; }
                    }
                    public void m() {
                        E e = new E();
                        String s = Objects.toString(e);
                        //@ check s != null && s.chars == e.modelString;
                    }
                }
                """
                ,"/tt/TestJava.java:14: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Objects.toString(Object, String) equals the argument's modelString only when the argument's toString() is modeled. */
    @Test(timeout = 120000)
    public void testObjectsToStringDefaultOptOut() {
        helpEsc("tt.TestJava", """
                package tt;
                import java.util.Objects;
                public class TestJava {
                    static final class E {
                        //@ public represents toStringModeled = false;
                        //@ public represents modelString = "x".chars;
                        public E() {}
                        @Override
                        public String toString() { return "y"; }
                    }
                    public void m() {
                        E e = new E();
                        String s = Objects.toString(e, "d");
                        //@ check s != null && s.chars == e.modelString;
                    }
                }
                """
                ,"/tt/TestJava.java:14: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** PrintStream.print(Object) appends the argument's modelString to the output only when the argument's toString() is modeled. */
    @Test(timeout = 120000)
    public void testPrintStreamPrintOptOut() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class E {
                        //@ public represents toStringModeled = false;
                        //@ public represents modelString = "x".chars;
                        public E() {}
                        @Override
                        public String toString() { return "y"; }
                    }
                    public void m(java.io.PrintStream ps) {
                        E e = new E();
                        //@ ghost \\string before = ps.outputText;
                        ps.print((Object) e);
                        //@ check ps.outputText == before + e.modelString;
                    }
                }
                """
                ,"/tt/TestJava.java:14: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** PrintStream.println(Object) appends the argument's modelString and a line end only when the argument's toString() is modeled. */
    @Test(timeout = 120000)
    public void testPrintStreamPrintlnOptOut() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class E {
                        //@ public represents toStringModeled = false;
                        //@ public represents modelString = "x".chars;
                        public E() {}
                        @Override
                        public String toString() { return "y"; }
                    }
                    public void m(java.io.PrintStream ps) {
                        E e = new E();
                        //@ ghost \\string before = ps.outputText;
                        ps.println((Object) e);
                        //@ check ps.outputText == before + e.modelString + CharSequence.eol.chars;
                    }
                }
                """
                ,"/tt/TestJava.java:14: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Control: Objects.toString(Object) does not equal the modelString of a different object. */
    @Test(timeout = 120000)
    public void testObjectsToStringOtherObjectControl() {
        helpEsc("tt.TestJava", """
                package tt;
                import java.util.Objects;
                public class TestJava {
                    static final class E {
                        //@ public represents toStringModeled = false;
                        //@ public represents modelString = "x".chars;
                        public E() {}
                        @Override
                        public String toString() { return "y"; }
                    }
                    public void m() {
                        E e = new E(); E e2 = new E();
                        String s = Objects.toString(e);
                        //@ check s != null && s.chars == e2.modelString;
                    }
                }
                """
                ,"/tt/TestJava.java:14: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Objects.toString(Object) reads the argument through an Object parameter, so the argument's own modeled toString() is not known there and the claim is not proved. */
    @Test(timeout = 120000)
    public void testObjectsToStringModeledViaObject() {
        helpEsc("tt.TestJava", """
                package tt;
                import java.util.Objects;
                public class TestJava {
                    static final class E {
                        //@ public represents modelString = "x".chars;
                        public E() {}
                        @Override
                        public String toString() { return "x"; }
                    }
                    public void m() {
                        E e = new E();
                        String s = Objects.toString(e);
                        //@ check s != null && s.chars == e.modelString;
                    }
                }
                """
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** PrintStream.print(Object) reads the argument through an Object parameter, so the argument's own modeled toString() is not known there and the claim is not proved. */
    @Test(timeout = 120000)
    public void testPrintStreamPrintModeledViaObject() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class E {
                        //@ public represents modelString = "x".chars;
                        public E() {}
                        @Override
                        public String toString() { return "x"; }
                    }
                    public void m(java.io.PrintStream ps) {
                        E e = new E();
                        //@ ghost \\string before = ps.outputText;
                        ps.print((Object) e);
                        //@ check ps.outputText == before + e.modelString;
                    }
                }
                """
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }

    /** Control: a final modeled class read through its own type has toString() equal to modelString. */
    @Test(timeout = 120000)
    public void testToStringModeledFinalDirect() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static final class E {
                        //@ public represents modelString = "x".chars;
                        public E() {}
                        @Override
                        public String toString() { return "x"; }
                    }
                    public void m() {
                        E e = new E();
                        String s = e.toString();
                        //@ check s.chars == e.modelString;
                    }
                }
                """
                );
    }

    /** Control: a Throwable's message is not equal to the modelString of a different object. */
    @Test(timeout = 120000)
    public void testThrowableMessageOtherObjectControl() {
        helpEsc("tt.TestJava", """
                package tt;
                public class TestJava {
                    static class E extends RuntimeException {
                        //@ public represents modelString = "x".chars;
                        public E(String m) { super(m); }
                        @Override
                        public String toString() { return "y"; }
                    }
                    public void m() {
                        E e = new E("m");
                        E e2 = new E("m"); Throwable t = new Throwable(e);
                        String s = t.getMessage();
                        //@ check s != null && s.chars == e2.modelString;
                    }
                }
                """
                ,"/tt/TestJava.java:7: verify: The prover cannot establish an assertion (Postcondition: $SPECS/java/lang/Object.jml:210:) in method toString",36
                ,"$SPECS/java/lang/Object.jml:210: verify: Associated declaration: /tt/TestJava.java:7:",11
                ,"/tt/TestJava.java:13: verify: The prover cannot establish an assertion (Assert) in method m",13
                );
    }
}
