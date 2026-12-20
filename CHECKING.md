# Checking the theorem

Install elan and use the pinned Lean 4.35.0-rc4 toolchain in this directory. Lake needs network access for the first dependency fetch. The mathlib revision is locked. To use prebuilt mathlib dependencies and check the whole project, run

    lake exe cache get
    bash verify.sh

The build compiles the upstream mathematical library and the extension. The wrapper then runs with warnings treated as errors and prints the statements and axiom dependencies. The original library may emit deprecation and style warnings. The summary in verification.txt gives the local toolchain, build result and wrapper output. The archive omits generated code, dependencies and the local cache.

The final two declarations are Cerny.Faster.decimal_reset and Cerny.Faster.decimal_bound in Faster/Decimal.lean. The first is a uniform existence theorem, the second is the asymptotic statement about the worst reset threshold. Neither takes a conjecture or a machine-specific certificate as input. The large integer comparison uses Lean's kernel. Check the printed definitions of chosen, makeScale, saving and Scale.fee to recover the stronger unsimplified constant.

## What to inspect

1. Read the definitions of run, IsReset and Synchronizing in Cerny/Basic.lean and rt and Rmax in Cerny/Main18.lean. The reset word is common to all states. Alphabet size is unrestricted.
2. Check Fast and window_choice in Faster/Windows.lean. One row holds for every set in its size range under the stated hypotheses. The finite lemma alone is conditional.
3. Compare Faster/Cut.lean, Sides.lean and HalfCut.lean with the rank bound in Cerny/Section45.lean. Each crossing pair is charged just once above the baseline.
4. Check the three parameter ranges in Faster/Plateau.lean and Quarter.lean. The time budgets use integer division.
5. Follow Faster/Outer.lean, Save.lean and Edge.lean for the normalized step costs. The ultrafilter proof in Faster/Main.lean handles arbitrary diverging counterexamples and removes strong connectivity. Faster/Explicit.lean takes the supremum. Faster/Compare.lean and Decimal.lean simplify the coefficient.

The wrapper checks for only propext, Classical.choice and Quot.sound on seven declarations. Independent review should check the statement, imported definitions and originality. A formal proof cannot establish priority.

The demo has its own test. Run node test.cjs to check the transition functions on all nonempty subsets for 2 through 12 states and verify each shortest reset by replay from every individual starting state. The proof does not import demo data.
