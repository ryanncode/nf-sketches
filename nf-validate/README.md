# NF-Validate: Core NF Logic Stratification Library

`nf-validate` is a zero-Mathlib Lean 4 library for checking and formally certifying weak stratification in Quine's New Foundations (NF) set theory. Rather than enforcing consistency through an infinite cumulative hierarchy of sets or universe levels, it reduces stratification to integer difference constraints over finite graphs and certifies every result with machine-checked soundness and completeness proofs.

## The Grammar of Weak Stratification

In Quine's New Foundations, a formula is stratifiable if every variable can be assigned an integer type level such that:

1. Equalities ($x = y$) place both variables at the same level: $l(x) = l(y)$.
2. Memberships ($x \in y$) raise the level by one: $l(y) = l(x) + 1$.
3. Strict level constraints ($x < y$) enforce $l(x) \le l(y) - 1$, while Quine ordered pairs remain flat ($l(p) = l(x) = l(y)$).

Under **weak stratification**, variables bound inside distinct quantifier scopes are partitioned into independent scoped variables while all atoms within a scope must stratify together—avoiding false positives across disjunctions or implications. By default (`EvalConfig.default`), declared Strongly Cantorian constants such as the Universal Set ($V \in V$) are permitted outside comprehensions while comprehension interiors (`{x | ...}`) remain strictly stratified; `EvalConfig.strict` enforces pure Quine NF with no bedrock exemptions.

## Architecture

### 1. Locally Nameless AST & Constraint Extraction

The AST separates propositional connectives and quantifiers from set-theoretic atomic relations (`eq`, `mem`, `lt`, Quine pairs/projections, and combinatory application/abstraction). Constraint extraction walks the formula directly—without exponential DNF expansion—emitting scoped integer difference edges for every atom:

* $x \in y$ produces a forward edge $(x, y, +1)$ and a backward edge $(y, x, -1)$.
* $x = y$ and Quine pairs produce bidirectional zero-weight edges.
* Directional relations ($x < y$, application, abstraction) produce signed upper-bound edges.

### 2. Three-Stage Constraint Solver

Every formula graph passes through a deterministic three-stage solver:

1. **Equality-Graph BFS ($O(V + E)$):** Resolves pure bidirectional NF constraints in linear time and extracts closed negative-weight cycles directly via BFS-tree lowest common ancestors.
2. **Tarjan SCC + Kahn DAG Shortest Paths ($O(V + E)$):** Collapses zero-weight equivalence cycles in a single pass and relaxes acyclic directed constraints in topological order.
3. **Bellman-Ford Fallback ($O(V \cdot E)$):** Handles arbitrary directed cyclic graphs, producing either a valid integer level assignment or an explicit negative-weight cycle witnessing an Extensionality Collision.

### 3. Machine-Checked Certification & Canonicity Audit

Certification is decoupled from solver heuristics through two total, structurally recursive checkers (`verifyWitness` and `verifyNegativeCycle`) backed by a zero-axiom constructive Bellman-Ford fallback (`TotalCertification.lean`) and formal proofs in `StratificationSoundness.lean`:

* **Total Certification & Cycle Extraction:** `KIterationBound.lean`, `TelescopingSum.lean`, `NegativeCycleExtraction.lean`, and `TotalCertification.lean` establish Bellman-Ford monotonicity, telescoping negative-cycle contradictions, a self-contained constructive finite-list Pigeonhole Principle, and total certification (`StratCert.valid` or `StratCert.invalid`, with no uncertified fallback branch) in pure Lean 4 `Init` with zero Mathlib dependency.
* **Automated Axiom & Flat-Universe Gate:** `NfValidate.PrintAxioms` audits 36 core declarations at build time, confirming that the executable checkers and fallback solver depend on zero axioms, the core certification and pigeonhole proofs depend on zero `Classical.choice`, no audited contract uses `sorry`, `native_decide`, or custom axioms, and every contract lives flat in `Type 0`/`Prop` with zero universe polymorphism.

## Building & Running

`nf-validate` requires only the pinned Lean 4 toolchain—no Mathlib or external packages.

```bash
# Build the library, frozen verification contracts, and PrintAxioms audit gate
lake build NfValidate NfValidate.Statements NfValidate.PrintAxioms

# Run the NFI vs. NFP diagnostic executable
lake build nf-validate && ./.lake/build/bin/nf-validate

# Run the acyclic/weak-stratification profiler
lake build profile-acyclic && ./.lake/build/bin/profile-acyclic
```

For interactive string parsing, theorem proving, and SMT-LIB v2 witness auditing, see [`parse-strat`](../parse-strat/README.md).

## Navigation
- ➡️ **Next in Pipeline:** [`seq-embed`](../seq-embed/README.md)
- 🏠 **Companion Engine:** [Monist (Rust/WGSL)](https://github.com/ryanncode/monist)
