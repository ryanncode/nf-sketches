# Untyped Combinatory Logic (`untyped-comb`)

The `untyped-comb` module serves as the bare-metal combinatory execution phase of the `nf-sketches` architecture. It systematically formalizes Quine's New Foundations (NF) logic not through classical dependent types or global hierarchies, but via raw, variable-free operational syntax.

## Overview

This Lean module bypasses the Calculus of Inductive Constructions to establish a flat operational domain. By applying Moses Schönfinkel and Haskell Curry's combinators ($S$, $K$, $I$, $U$), the system maps Extensionality Collisions natively.

Standard execution of highly saturated impredicative sets (e.g., $V \in V$) exhausts memory boundaries due to unbounded recursion. `untyped-comb` solves this through:

1. **Algorithmic T-Weaking**: Implements Thomas Forster's $T$-operator ($x \mapsto \iota"x$) as a total checked topological shift (`Topological.lean`) that stabilizes impredicative level offsets and explicitly rejects downward shifts.
2. **Acyclic Combinatorial Translation & Cycle GC**: Uses hash-consed Directed Acyclic Graphs (DAGs), iterative $O(V+E)$ Tarjan strongly connected component (SCC) contraction, and multi-node disconnected cycle reclamation (`reclaimDisconnectedCycles`) to isolate cyclic regressions cleanly.
3. **SCC-Scoped Karp MCM, Fixpoints & Interaction Monoids**: Pairs fuel-enforced `lazy_thunk` suspensions with SCC-scoped exact integer/rational Karp Minimum Cycle Mean (MCM) bounds (`UntypedComb.MCM`, capped at 512 vertices per SCC by default), verified Knaster-Tarski fixpoint lattice laws (`Fixpoint.lean`), and a law-bearing `InteractionMonoid` (`InteractionMonoid.lean`) to establish firm K-Iteration limits that halt negative-weight cycles at zero steps.
4. **Bounded-Pole Interactive Realizability (`UntypedComb.Realizability`)**: Rather than forcing untyped self-referential combinators into a restrictive static termination type system, open terms are specified behaviorally by coupling them with counter-environments and checking convergence inside a Karp-MCM-bounded pole—backed by constructive adequacy and fuel-monotonicity theorems mirrored 1-to-1 in Rust's `monist-comb`.
5. **Combinatory Standard Library (`CombLib`)**: Provides Church-encoded booleans, numerals, recursion, lists, self-models, bracket-abstracted Frege-Russell numerals (`FregeRussell.lean`), and live pole-telemetry diagnostics alongside experimental sketches for cardinal multiplication, holographic exclusion, and categorical NF semantics.

## Build and Run

To build the package (zero Mathlib required) and run the DAG, exact Karp MCM, and bounded-pole realizability tests:

```bash
cd untyped-comb
lake build
lake env lean UntypedComb/DAGTests.lean
```

### Profiling Performance Limits

You can stress-test the raw boundary limits of the logic engine (testing combinatory logic complexity independent of Lean internals) using the custom `profile-comb` tool. This tests topological translation of deep graphs (up to 4,096 depth) and aggressive evaluation loops against paradoxical self-reference ($V \in V$).

```bash
lake build profile-comb
./.lake/build/bin/profile-comb
```