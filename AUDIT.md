# NF Sketches: Technical Audit & Verification Status Report

## Executive Summary

This report documents the verified architecture, formal proofs, cross-language differential guarantees, and quarantined experimental modules of `nf-sketches` across all four Lake packages (`nf-validate`, `parse-strat`, `seq-embed`, and `untyped-comb`), synchronized 1-to-1 with the Rust `monist` workspace.

All core verification packages compile cleanly under Lean `v4.32.0-rc1` with **zero `sorry`**, **zero custom `axiom`**, and **zero `native_decide`** in core proof obligations.

---

## 1. Verified Core: `nf-validate`

### 1.1 Canonical AST & Hybrid SC Semantics (`NfValidate.lean`)
- **AST Parity:** `Atomic` (`eq`, `mem`, `lt`, `qpair`, `qproj1`, `qproj2`, `app`, `lam`) and `Formula` (`atom`, `neg`, `conj`, `disj`, `impl`, `univ`, `exist`, `comp`) match Rust `monist-core` 1-to-1. `Atomic.lt x y` encodes `l(x) ≤ l(y) - 1` (`y -> x` weight `-1`).
- **Strict Conjunctive Weak Stratification:** All atomic constraints in a scope must stratify simultaneously; there is no DNF "any-branch" partial-stratification loophole.
- **Hybrid Universal Set (`V ∈ V`) & SC Bedrock (`EvalConfig`):**
  - `EvalConfig.strict`: Pure Quine NF weak stratification (all self-membership fails).
  - `EvalConfig.default`: Pre-registers `"V"` in `scConstants`, neutralizing membership edges touching declared SC constants strictly **outside comprehensions** (`inComp = false`). Undeclared `x ∈ x` and all comprehension interiors (`{x | ...}`, `{V | V ∈ V}`) remain strictly stratified (`IsStratifiedWithSC`).

### 1.2 Three-Tier Solver & Kernel-Decidable Checkers
1. **Tier 1 (`solveEqualityBFS`)**: True $O(V+E)$ BFS potential assignment + LCA negative-cycle extraction for bidirectional equality/membership/Quine-pair graphs.
2. **Tier 2 (`tarjanSCCZero` + Kahn DAG)**: Iterative Tarjan 0-weight SCC contraction + DAG shortest-path solver for acyclic DAGs with directed `<`/`App`/`Lam` edges.
3. **Tier 3 (`bellmanFord`)**: General Bellman-Ford fallback with cycle reconstruction.
4. **Total Certified Verification (`checkStratCertified`)**: Every solver result is independently checked by pure structural-recursion functions `verifyWitness` and `verifyNegativeCycle`, which reduce directly in the Lean kernel (`by decide`).

### 1.3 Machine-Checked Soundness & Completeness (`NfValidate/StratificationSoundness.lean`)
Both directions are formally proven with zero `sorry` / `axiom` / `native_decide`:
- **Soundness:** `certified_stratification_sound` (`verifyWitness = true → IsStratifiedWithSC cfg f`) and `certified_strict_sound` (`IsStratified f`), plus `stratification_sound` and `checkStrat_sound`.
- **Completeness (Contradiction Certification):** `certified_stratification_complete` and `certified_strict_complete` (`verifyNegativeCycle = true → ¬ IsStratifiedWithSC cfg f` / `¬ IsStratified f`), grounded in telescoping sums (`TelescopingSum.lean`) and `no_valid_context_for_negative_cycle` (`GraphSemantics.lean`).

---

## 2. Verified Core: `parse-strat`

### 2.1 Unified Non-Panicking Parser (`ParseStrat/Parser.lean`)
Full ASCII and Unicode grammar matching Rust `monist-parser` 1-to-1: connectives (`/\`, `&`, `∧`, `\/`, `∨`, `~`, `¬`, `->`, `→`, `<->`, `↔`), relations (`=`, `in`, `e`, `∈`, context-sensitive infix `subset` / `⊆`, `<`), quantifiers (`forall`/`∀`, `exists`/`∃` with `.` or `,` and multi-variable binders), comprehensions (`{x | P}`), finite set literals (`{a, b}`, `{{x}, {x, y}}`), Quine pairs (`QPair`, `QProj1`, `QProj2`), De Bruijn binding + monotonic scope IDs, and strict EOF/delimiter validation.

### 2.2 Sound 20-Tactic ITP (`ParseStrat/ITP.lean`, `Main.lean`)
All 20 tactics are wired and synchronized 1-to-1 with `monist-seq` / `monist-cli` / `monist-wasm`:
- `refl` and `collapse_loop` use **only positive equality hypotheses** in context (`collectPositiveEqs`), preventing false proofs from negated/disjunctive hypotheses or unproved targets.
- `stratify` verifies holistic `ctx ∧ target` stratification and closes goals **only** for admissibility targets (`{x | P}`, `x = x`, or declared SC-neutralized `V ∈ V`).
- `cut` is topologically gated via `checkStratCertified` (intercepting unstratifiable cuts as `Extensionality Collision!`).
- `qed` verifies zero remaining goals and registers the original theorem formula into `env.theorems`.
- Verified by `Tests/test_suite.lean` (15 formula assertions + 11 REPL transcript checks asserting exact stdout expectations) and cross-repo parity against `monist-cli repl`.

### 2.3 Certified SMT-LIB v2 Auditor (`ParseStrat/SmtIngest.lean`)
Strict S-expression tokenizer/parser reading Rust's exported SMT-LIB v2 blocks (`(<= (- dst src) w)` mapped cleanly to edge `src -> dst` weight `w`), independently certifying both Rust's and Lean's witnesses/cycles via `verifyWitness`/`verifyNegativeCycle` and exiting non-zero on any mismatch or tampered witness.

---

## 3. Verified Core: `seq-embed`

`seq-embed/Main.lean` models Gentzen's Sequent Calculus for NF with:
- Right-sequent axioms `extensionality : Derivation ⟨Γ, mkExtensionalityAxiom :: Δ⟩` and `compR : Derivation ⟨Γ, mkComprehensionAxiom n_x n_y phi :: Δ⟩` (gated by freshness `Var.free n_x ∉ freeVars phi` and kernel `by decide` via `verifyWitness`), plus premise-taking `compL`.
- Eigenvariable freshness checks (`Var.free y ∉ freeVars A`, `Γ`, `Δ`) on `univR` and `existsL`.
- Scoped `reduceCut`: implements propositional principal reductions (`conj`, `disj`, `impl`, `neg`, `weakenL`, `weakenR`) and executes the Crabbé impredicative substitution / Extensionality Collision diagnostic on `compR` cuts; quantifier principal cuts and structural permutations explicitly return `ReductionError.NotImplemented` (full derivation substitution is tracked in `prd-nf-sketches.md` §6.1).

---

## 4. Verified Core vs. Quarantined Modules in `untyped-comb`

### 4.1 Verified Core (`untyped-comb`)
- `UntypedComb/MCM.lean`: Fixed Karp Minimum Cycle Mean (`calculateMinimumCycleMean` maps unreachable `fn_row[v] == inf` to `inf` rather than `negInf`, so acyclic graphs return `none` and negative cycles return their exact mean `< 0`), plus `normalizeWithMCM`.
- `UntypedComb/DAG.lean`: Hash-consed DAG lowering (`addNode` shares identical subterms), safe `isCyclicSCC`, and explicit cyclic fixpoint graph construction (`buildCyclicGraph`) exercising Tarjan SCC + `U`-projection collapse.
- `UntypedComb/Reduction.lean`: SKI/T reduction with fuel-enforced `lazy_thunk` (`0` halts with `THUNK_BUDGET_EXHAUSTED`) and caller-configurable Knaster-Tarski `(scLattice, scStep)` verification.
- All 40 `#eval` assertions across `LazyTests.lean`, `DAGTests.lean`, `Tests.lean`, and `CombLib/Tests.lean` evaluate to `true`.

### 4.2 Quarantined Experimental / Interface-Sketch Modules
The following modules carry explicit `EXPERIMENTAL / INTERFACE SKETCH` headers and are **not** part of the formally verified core (deferred roadmap tracked in `prd-nf-sketches.md` §6.2–6.3):
- **Categorical Sketches:** `UntypedComb/Categorical.lean`, `UntypedComb/CombLib/YonedaTest.lean`, `UntypedComb/ExPrograms/RelativeAdjunction.lean` (record signatures without category/functor/isomorphism laws).
- **Partial / Symbolic Combinator Sketches:** `UntypedComb/Diagnostic.lean`, `UntypedComb/CombLib/{FregeRussell,Cardinals,Holographic}.lean` (note: `Holographic.isolateContradictions` runs genuine Karp MCM cycle detection, whereas symbolic search wrappers remain prototypes).
- **Speculative Physics / Agent Simulations:** `UntypedComb/CombLib/{Observables,Spectrometer,Particles,Accelerator,Agent}.lean` and `UntypedComb/ExPrograms/{ColliderSimulation,AgenticReflection,AgenticPlanning}.lean`.
