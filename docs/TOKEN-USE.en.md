# Spending reasoning tokens on new mathematics

[简体中文](TOKEN-USE.md) · **English** · [Home](../README.en.md) · [Failed approaches](FAILURES.en.md)

The first change suggested by rounds 1–187 is to **find the smallest test that can distinguish a conjecture from its alternatives and state when to change course**. This avoids repeatedly deriving consequences of a false assumption. Shorter logs mainly reduce input, and shorter reports mainly reduce visible output. Neither gives a direct measure of reasoning tokens saved.

## What the records tell us

The [session statistics for rounds 1–132](PROVENANCE.md) give cumulative counts. Cached input is included in input, and reasoning output is included in output.

| Count | Recorded value | Interpretation |
| --- | ---: | --- |
| Input | 621,263,095 | Cached input accounts for 618,082,816, about 99.49%. The difference is 3,180,279. |
| Output | 2,051,539 | Reasoning output accounts for 660,256, about 32.18%. |
| Total | 623,314,634 | Input plus output. This figure does not establish weekly quota use, billing or the cost of any individual approach. |

The first 132 rounds recorded 19 context compactions. The aggregate figures cannot attribute reasoning use to a particular compaction, agent or proof. The practices below follow from recorded failures. Their savings have yet to be measured.

## Where to prevent repeated work first

| Priority | Project example | Decision rule |
| --- | --- | --- |
| 1. Look for identical inputs with different outputs | In [round 18](../CausalClosure18.md), two positions in one section started with endpoint correlations $(0,0)$ and diverged after adding one layer. | Stop deriving a position-independent two-number recurrence. Retry only after introducing information that distinguishes the positions. |
| 2. Separate falsification from pattern finding | In [round 97](../Resume97.md), at $e^K=5/4$ increasing the tilted circumference from 2 to 3 raised the minimal degree of the leading root from 4 to 7. | Circumference 3 already excludes a uniform quartic with rational coefficients valid at that point. Extending to 7 needs a separate question, such as how the degree grows. |
| 3. Check a small case independently before generalizing | [Round 182](../Resume182.md) omitted a denominator correction. The entries 305 and 10597 should have been 1 and 5347. | Compare the recurrence term by term against [full-graph enumeration](../Test182.py). Record the first disagreement and check normalization before generalizing the [identity](../Shell182Close.lean). |
| 4. Check the hypotheses before reusing a counterexample | The alternative spectrum in [round 187](../Match187.md) can match a prescribed finite expansion window and a finite set of compatible local tests. | To prove differential transcendence of $G(K,0)$, a few more fixed leading terms face the same obstruction. More coefficients can still help discover a recurrence. |
| 5. Diagnose Lean failures first | In [round 40](../Simulation40.md), the recurring line 11 belonged to a wrapper. The first source error was at line 5, column 4. | Capture the first source diagnostic, goal and exit code. Distinguish tokenization, types, cache problems and memory limits. A failed build alone cannot refute a theorem. |

## Automate mechanical work

- **Reading.** Start with the latest handoff, the relevant counterexample and the hypotheses of the target theorem. Open earlier sources only to trace a specific step.
- **Delegation.** Parallelize a question when the checks are independent. One contributor might enumerate lattice configurations while another checks the cutoff radius. Use scripts for enumeration, hashing and comparing tables. Ask each agent for the result, first counterexample or gap, and evidence path. Retain full proofs and logs for review.
- **Verification.** For the round 187 archive, `python verify_rounds.py 187` prints 2 lines. The batch command `python verify_rounds.py` prints 40 lines. The [original round 187 log](../Verified187.log) has 95 lines. These serve different purposes. After Lean source changes, rebuild affected modules and dependent targets. Run the full relevant audit before release. Return only the summary and exceptions to the conversation.

## A reusable handoff

> Keep the goal of an exact solution of the three-dimensional Ising model and retain $K$. Test one precise claim this round. State the assumptions, the smallest counterexample test and the stopping rule. Automate enumeration, coefficient comparisons and repetitive checks. If the claim fails, save the first discrepancy and specify what it excludes. If it passes, identify the missing step for arbitrary scale. Verify key identities in Lean and keep full logs. Record only new results, evidence paths, unresolved conditions and the next test in the handoff.

For the [current eighth-order identity](../Recover187.md), compute the nine positive-distance coefficients independently from the lattice edges. Compare the weighted sum to $-1256$ only after freezing the results. If they disagree, trace the discrepancy first. If they agree, test the tenth-order four-spin correction in the [research plan](next-187.md). Keep the target value out of the input calculation.

## How to measure savings

Compare tasks of similar difficulty with the same acceptance criteria. When cumulative counts cover the same scope, record the change in reasoning output $\Delta R$ between the start and end of each task. Track uncached input, output, verification results and new counterexamples or theorems separately. Split the counts at resets and avoid adding overlapping parent and agent totals. Compare $\Delta R$ for the same standard of evidence and include unsuccessful attempts, so that skipping checks cannot appear as an efficiency gain.
