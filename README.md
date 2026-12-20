# <div align="center">The NF Sketches Lab</div>

_A machine-checked Lean 4 verification and theorem-proving lab for Quine's New Foundations (NF) weak stratification, certified SMT-LIB v2 differential auditing, sequent calculus diagnostics, and bounded combinatory reduction — synchronized 1-to-1 with Rust ([The Monist Engine](https://github.com/ryanncode/monist))._

<div align="center">
  <br>
  <a href="https://ryanncode.github.io/nf-sketches/"><strong>Read the Docs</strong></a>
  &nbsp;&nbsp;&nbsp;&nbsp; | &nbsp;&nbsp;&nbsp;&nbsp;
  <a href="https://firstsynth.dev/"><strong>First Synth</strong></a>
  &nbsp;&nbsp;&nbsp;&nbsp; | &nbsp;&nbsp;&nbsp;&nbsp;
  <a href="https://thing.rodeo/monism/"><strong>Visit the Blog</strong></a>
  <br><br>
</div>

---

## The Dual-Verification Pipeline

**NF Sketches** is the formal Lean 4 half of the **Differential Equivalence Testing** pipeline paired with [The Monist Engine](https://github.com/ryanncode/monist):

1. **Certified Solver & Formal Proofs (`nf-validate`)**: Enforces strict conjunctive weak stratification (all atoms within a scope stratify together; no DNF partial-branch loophole) using a 3-tier solver ($O(V+E)$ BFS potential + LCA cycle extraction, iterative Tarjan 0-weight SCC + Kahn DAG shortest path, and Bellman-Ford fallback). Every SAT witness and UNSAT negative cycle is checked by total kernel-decidable functions (`verifyWitness` and `verifyNegativeCycle`) backed by machine-checked **soundness and completeness** theorems in `NfValidate/StratificationSoundness.lean` (zero `sorry`, zero `axiom`, zero `native_decide`).
2. **Hybrid Universal Set (`V ∈ V`) & SC Bedrock (`EvalConfig`)**:
   - **Default Mode (`EvalConfig.default`)**: Neutralizes membership edges touching declared Strongly Cantorian constants (`["V"]` by default) strictly **outside comprehensions** (`inComp = false`). Undeclared `x ∈ x` and all comprehension interiors (`{x | ...}`, `{V | V ∈ V}`) remain strictly stratified (`IsStratifiedWithSC`).
   - **Strict Pure NF Mode (`EvalConfig.strict` / `--eval-strict`)**: Pure Quine NF weak stratification with zero SC exemptions.
3. **Strict S-Expression SMT-LIB v2 Certification (`parse-strat --ingest-smt`)**: Parses SMT-LIB v2 witnesses exported by Rust `monist`, independently certifies both Rust's and Lean's witnesses/cycles, and exits non-zero on any malformed input, tampered witness, or status discrepancy.

---

## Setup and Building

This repository contains 4 interconnected Lake packages (`nf-validate`, `untyped-comb`, `seq-embed`, `parse-strat`) pinned to Lean `v4.32.0-rc1` (see each package's `lean-toolchain`). Always `cd` into a package directory before invoking `lake`.

### Quick Build & Test

```bash
# 1. Build core stratification library & soundness/completeness proofs
cd nf-validate && lake build

# 2. Build untyped combinators & verify core test suites
cd ../untyped-comb && lake build
lake env lean UntypedComb/LazyTests.lean
lake env lean UntypedComb/DAGTests.lean
lake env lean UntypedComb/Tests.lean
lake env lean UntypedComb/CombLib/Tests.lean

# 3. Build and run Gentzen sequent-calculus diagnostics
cd ../seq-embed && lake build && lake exe seq-embed

# 4. Build the unified ITP REPL / SMT-LIB auditor & run full automated test suite
cd ../parse-strat && lake build
lake env lean Tests/test_suite.lean
```

### Hello World: CLI & Interactive REPL

```bash
cd parse-strat

# Evaluate formulas directly (default SC-Bedrock vs strict pure NF)
lake exe parse-strat --eval "V in V"
lake exe parse-strat --eval-strict "V in V"
lake exe parse-strat --eval "{x | ~(x in x)} in {x | ~(x in x)}"

# Launch the 20-tactic interactive theorem prover REPL
lake exe parse-strat
```

---

## Core Packages

### Verified Core Modules

#### 1. `nf-validate`: Core Stratification Engine & Formal Proofs
- `NfValidate.lean`: Canonical AST (`Atomic` + `Formula` with `exist`), `EvalConfig`, 3-tier solver (`solveEqualityBFS`, `tarjanSCCZero`, `bellmanFord`), total checkers (`verifyWitness`, `verifyNegativeCycle`), and subsystem classifiers (`satisfiesNFP`, `satisfiesNFI`).
- `NfValidate/StratificationSoundness.lean`: Kernel-checked soundness and completeness theorems (`certified_stratification_sound`, `certified_strict_sound`, `certified_stratification_complete`, `certified_strict_complete`, `stratification_sound`, `checkStrat_sound`).

#### 2. `parse-strat`: Unified Parser, 20-Tactic ITP REPL & SMT-LIB Auditor
- `ParseStrat/Parser.lean`: Non-panicking ASCII + Unicode recursive-descent parser with 1-to-1 grammar parity with Rust `monist-parser`.
- `ParseStrat/ITP.lean` & `Main.lean`: Sound 20-tactic ITP (`intro`, `exact`, `apply`, `split`, `left`, `right`, `destruct`, `rw`/`rewrite`, `refl`, `simp`, `have`, `cut`, `focus_hyp`, `defer`, `stratify`, `elevate`, `collapse_loop`, `sc_cut`, `schonfinkel`, `step`) with 1-to-1 parity with `monist-cli` and `monist-wasm`.
- `ParseStrat/SmtIngest.lean`: Strict S-expression SMT-LIB v2 parser and certified cross-repo verifier.

#### 3. `seq-embed`: Stratified Gentzen Sequent Calculus Diagnostics
- `seq-embed/Main.lean`: Deep sequent calculus embedding with right-sequent axioms (`extensionality`, `compR` gated by kernel-decidable `verifyWitness` and freshness `Var.free n_x ∉ freeVars phi`), premise-taking `compL`, propositional cut reductions, and Crabbé Extensionality Collision diagnostics.

#### 4. `untyped-comb` (Core): Bounded Combinatory Reduction, DAG Sharing & Karp MCM
- `UntypedComb/{Core,Reduction,DAG,MCM,Fixpoint,Topological}.lean`: SKI/T/U combinator term rewriting, fuel-enforced `lazy_thunk`, hash-consed DAG + explicit cyclic fixpoint graph (`buildCyclicGraph`), Tarjan SCC isolation, Knaster-Tarski `verifySCStability`, and fixed Karp MCM cycle detection (`calculateMinimumCycleMean`, `normalizeWithMCM`).
- Core Church encodings in `UntypedComb/CombLib/{Booleans,Numerals,Recursion,Lists,SelfModels}.lean`.

### Experimental / Quarantined Interface Sketches
The following exploratory modules in `untyped-comb` are explicitly marked as **EXPERIMENTAL / INTERFACE SKETCH** and are separated from the verified core (see `AUDIT.md` and `prd-nf-sketches.md` §6):
- `UntypedComb/Categorical.lean`, `UntypedComb/CombLib/YonedaTest.lean`, `UntypedComb/ExPrograms/RelativeAdjunction.lean` (SPE categorical interface sketches without category/functor laws).
- `UntypedComb/Diagnostic.lean`, `UntypedComb/CombLib/{FregeRussell,Cardinals,Holographic}.lean` (partial/symbolic combinator sketches; note `Holographic.isolateContradictions` executes real Karp MCM detection).
- `UntypedComb/CombLib/{Observables,Spectrometer,Particles,Accelerator,Agent}.lean` & `UntypedComb/ExPrograms/{ColliderSimulation,AgenticReflection,AgenticPlanning}.lean` (speculative physics/agent simulations).

---

## License

This project is licensed under the GNU Affero General Public License v3 (AGPLv3) - see the [LICENSE](LICENSE) file for details.
