import UntypedComb.CombLib.CausalGraph
import UntypedComb.CombLib.Accelerator
import UntypedComb.CombLib.Observables
import UntypedComb.CombLib.Particles
import UntypedComb.CombLib.Spectrometer
import UntypedComb.DAG
import UntypedComb.Realizability

open CombLib.Accelerator
open CombLib.Observables
open CombLib.Particles
open CombLib.Spectrometer
open UntypedComb

/--
Bounded-pole topological collision and decay telemetry driven by live
`evalInPole`, `toGraph`, and `timed_syntactic_decay` measurements.
-/
def execute_particle_collision : IO Unit := do
  IO.println "Initializing Causal Collider & Spectrometer..."

  let particle_1 := electron_knot
  let particle_2 := electron_knot

  let p1_mass := measure_rest_mass particle_1
  let p1_mq := compute_mq_ratio particle_1
  let p1_rand := measure_algorithmic_randomness particle_1

  IO.println s!"Target Loaded (Electron Knot): Structural Weight={p1_mass}, Node/Wire={p1_mq}, Sharing={p1_rand}"

  let energy_level := 3
  let beam_A := accelerate particle_1 energy_level
  let beam_B := accelerate particle_2 energy_level
  let collision_event := collide beam_A beam_B

  let (final_products, ticks) := timed_syntactic_decay collision_event 128
  let g := toGraph collision_event
  let resonance := measure_resonance_magnitude ticks 128.0
  let coupling := compute_coupling_constant ticks g.nodes.size

  IO.println s!"Collision Graph: {g.nodes.size} nodes, {g.edges.size} edges"
  IO.println s!"Measured Decay Ticks: {ticks}, Bounded Step Ratio={resonance}, Interaction Density={coupling}"
  let sc_wrapped := verify_sc_stability final_products
  IO.println s!"SC Stability Gate: isStronglyCantorian={isStronglyCantorian sc_wrapped}"

#eval! execute_particle_collision
