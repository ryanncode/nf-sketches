# <div align="center">The NF Sketches Lab</div>

_A machine-checked Lean 4 verification and theorem-proving lab for Quine's New Foundations (NF) weak stratification, sequent calculus diagnostics, and bounded combinatory reduction._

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

Structural certainty requires mathematical rigor. This repository serves as the formal Lean 4 half of our synchronized **Differential Equivalence Testing** pipeline, paired 1-to-1 with the Rust implementation in [The Monist Engine](https://github.com/ryanncode/monist).

When Monist evaluates a formula, it exports a standard SMT-LIB v2 witness carrying both the difference constraints and the originating formula metadata. NF Sketches independently re-parses the formula to confirm constraint parity, solves the graph on its own, and certifies both Rust's and Lean's results against total checkers backed by machine-checked soundness and completeness proofs.

**The Core Motivation:** Traditional set theories and type systems (ZFC, Homotopy Type Theory, Coq, Lean) avoid self-referential paradoxes through infinite hierarchical towers of universes (`U0 : U1 : U2 ...`). **NF Sketches** explores a flat alternative based on **Syntactic Monism**: shifting consistency enforcement onto topological stratification constraints over difference-constraint graphs. By default, pure 1937 Quine NF evaluates closed definable constants such as the Universal Set ($V \in V$) and `Empty` conservatively via occurrence-polymorphic desugaring (preserving every membership edge, backed by a zero-Mathlib conservativity theorem), while `--eval-strict` checks raw syntax and `--eval-counting` enables genuinely Strongly Cantorian domains (`N` under Rosser's Axiom of Counting) while rejecting `V` per Specker's theorem.

---

## Setup and Building

This repository contains four interconnected Lake packages (`nf-validate`, `untyped-comb`, `seq-embed`, and `parse-strat`). Always `cd` into a package directory before invoking `lake` so `elan` picks up the pinned Lean toolchain.

### Quick Build & Verification

```bash
# 1. Core stratification library, soundness/completeness proofs, and axiom audit gate
cd nf-validate && lake build

# 2. Untyped combinator engine and test suites
cd ../untyped-comb && lake build
lake env lean UntypedComb/DAGTests.lean
lake env lean UntypedComb/LazyTests.lean
lake env lean UntypedComb/Tests.lean

# 3. Gentzen sequent calculus diagnostics
cd ../seq-embed && lake build && lake exe seq-embed

# 4. Unified ITP REPL, SMT-LIB v2 auditor, and automated test suite
cd ../parse-strat && lake build
lake env lean Tests/test_suite.lean
```

All four packages (`nf-validate`, `parse-strat`, `seq-embed`, and `untyped-comb`) are completely Mathlib-free and build directly on Lean 4's core `Init` library, with zero `Classical.choice` in the executable certification checkers and core soundness proofs.

### Hello World: Your First Evaluation

Evaluate formulas directly from the command line or open the interactive REPL:

```bash
cd parse-strat

# Universal Set V ∈ V passes conservatively in Pure NF, fails under raw syntax (--eval-strict)
lake exe parse-strat --eval "V in V"
lake exe parse-strat --eval-strict "V in V"

# Unstratified induction over N passes under opt-in Axiom of Counting (--eval-counting)
lake exe parse-strat --eval-counting "{n | n in N /\ n in A /\ {n} in B /\ A = B}"

# Russell's Paradox triggers an Extensionality Collision
lake exe parse-strat --eval "{x | ~(x in x)} in {x | ~(x in x)}"

# Launch the 20-tactic interactive theorem prover REPL
lake exe parse-strat
```

---

## Core Packages

The repository separates formal stratification proofs, interactive theorem proving, sequent diagnostics, and combinatory reduction into four Lake packages.

### 1. `nf-validate`: Core Stratification Library & Formal Proofs

Reduces weak stratification of first-order NF formulas to weighted difference-constraint graphs solved via a three-stage pipeline: a linear-time equality BFS solver, iterative Tarjan zero-weight SCC contraction with Kahn DAG shortest paths, and a total constructive Bellman-Ford fallback (`TotalCertification.lean`) that eliminates any uncertified branch. Every positive witness and negative-weight cycle is checked by zero-axiom executable verifiers backed by machine-checked soundness, completeness, constructive finite-list pigeonhole, and closed-constant conservativity (`ClosedConstantConservativity.lean`) proofs. A build-time audit gate (`NfValidate.PrintAxioms`) checks 47 core declarations, confirming that the executable checkers and desugarer use zero axioms, the core certification and conservativity proofs use zero `Classical.choice`, and every audited contract lives flat in `Type 0`/`Prop` with no `sorry`, `native_decide`, or universe polymorphism.

### 2. `parse-strat`: Interactive Theorem Prover & SMT-LIB Auditor

Provides an ASCII and Unicode formula parser, a 20-tactic interactive theorem prover REPL synchronized with Rust `monist`, and a strict S-expression SMT-LIB v2 witness auditor (`--ingest-smt`). When formula-source metadata is present, the auditor independently re-parses the originating formula and verifies exact constraint-set parity before accepting any witness or negative cycle, exiting non-zero on tampered or malformed inputs.

### 3. `seq-embed`: Stratified Gentzen Sequent Calculus

A deep embedding of Gentzen's Sequent Calculus in Lean that gates comprehension axioms through kernel-verified stratification witnesses and variable freshness checks. Its `reduceCut` engine models propositional cut reductions and Crabbé's Extensionality Collision diagnostics when impredicative substitutions break stratification bounds.

### 4. `untyped-comb`: Bounded Combinatory Logic & Interactive Realizability

A variable-free combinatory execution laboratory (`S`, `K`, `I`, `U`) featuring SKI bracket abstraction, fuel-enforced lazy thunks, hash-consed DAGs with multi-node disconnected cycle reclamation, iterative Tarjan SCC flattening, SCC-scoped exact integer/rational Karp Minimum Cycle Mean (MCM) bounds (`UntypedComb.MCM`), verified Knaster-Tarski fixpoint lattice laws, a law-bearing `InteractionMonoid`, total checked algorithmic `T`-weaking, live `NfValidate` diagnostics, and core Church and Frege-Russell encodings. It also includes a total, constructive bounded-pole interactive realizability layer (`UntypedComb.Realizability`) that specifies open untyped terms via counter-environments and Karp MCM step budgets rather than restrictive static termination types.

### Experimental Sketches

Several exploratory modules are clearly separated from the verified core and remain work-in-progress interface sketches rather than formally proved results: `nf-validate/Experimental/BowlerTranslation.lean`, the categorical signatures in `UntypedComb/Categorical.lean` (alongside `YonedaTest.lean` and `RelativeAdjunction.lean`), placeholder cardinal multiplication in `Cardinals.lean`, symbolic exclusion wrappers in `Holographic.lean`, and exploratory physics/agent models (`Particles.lean`, `Agent.lean`).

---

## License

This project is licensed under the GNU Affero General Public License v3 (AGPLv3) - see the [LICENSE](LICENSE) file for details.
