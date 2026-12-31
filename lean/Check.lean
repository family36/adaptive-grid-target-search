import Cutoff
import CutBlocked
import CutDisclosure
import CutExamples
import CutTests

/-! Independent elaboration of the two frozen goals, followed by a declaration audit.
Keep the theorem statements and the geometry signature independent of the proofs. -/

universe u

example : Cutoff.CutoffClaim.{u} := Cutoff.cutoff
example : Cutoff.MClaim.{u} := Cutoff.corollaryM
example {n K : ℕ} {δ : ℝ} : Cutoff.Params n K δ → Cutoff.Cover n K δ :=
  Cutoff.geometry

section
open MeasureTheory Cutoff

example (n K : ℕ) (δ : ℝ) (h : Params n K δ) (Ω : Type u)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Process Ω n K) (v : Valid μ p) :
    (∀ᵐ ω ∂μ, μ[({ω | p.σ ω = K ∧ (p.lastTime ω : ℝ) <
       (2 : ℝ)^(-52 : ℤ) * n * (K : ℝ)^(1 + δ)} : Set Ω).indicator
       (fun _ => (1 : ℝ)) | p.I] ω ≤ (2 : ℝ)^(1 - 15 * (K : ℝ)/16)) ∧
      (2 : ℝ)^(1 - 15 * (K : ℝ)/16) ≤ 1/2 :=
  cutoff n K δ h Ω μ p v

example (n K : ℕ) (δ : ℝ) (h : Params n K δ) (Ω : Type u)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Process Ω n K) (v : Valid μ p) (hm : p.IsM) :
    1/4 ≤ μ.real {ω | p.σ ω < K} ∨
    1/4 ≤ μ.real {ω | (2 : ℝ)^(-52 : ℤ) * n * (K : ℝ)^(1 + δ) ≤ (p.lastTime ω : ℝ)} :=
  corollaryM n K δ h Ω μ p v hm

example (n K : ℕ) (δ : ℝ) (h : Params n K δ) (Ω : Type u)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Process Ω n K) (v : Valid μ p) (hm : p.IsM) :
    1/4 ≤ μ.real {ω | ∃ k < K, ∃ x, p.a k ω = some x ∧ ¬p.CanReach k ω x} ∨
    1/4 ≤ μ.real {ω | limit n K δ ≤ (p.lastTime ω : ℝ)} :=
  corollaryM.blocked_dichotomy h v hm
end

#print Cutoff.CutoffClaim
#print Cutoff.MClaim
#print Cutoff.Cover
#print Cutoff.Process.Record
#print Cutoff.Valid
#print Cutoff.Process.IsM

#check @R0067.Cell
#print axioms R0067.Cell
#check @R0067.Adj
#print axioms R0067.Adj
#check @R0067.Scale
#print axioms R0067.Scale
#check @R0067.Partition.piece_eq_iff
#print axioms R0067.Partition.piece_eq_iff
#check @R0067.block_card
#print axioms R0067.block_card
#check @R0067.crossings
#print axioms R0067.crossings
#check @R0067.crossings_nodup
#print axioms R0067.crossings_nodup
#check @R0067.crossing_midpoints_nodup
#print axioms R0067.crossing_midpoints_nodup
#check @R0067.Compressed.card_V
#print axioms R0067.Compressed.card_V
#check @R0067.Compressed.actual_connected
#print axioms R0067.Compressed.actual_connected
#check @R0067.Compressed.pos_injective
#print axioms R0067.Compressed.pos_injective
#check @R0067.Compressed.trace_drawing
#print axioms R0067.Compressed.trace_drawing
#check @R0067.Compressed.side_drawing
#print axioms R0067.Compressed.side_drawing
#check @R0067.Compressed.paths
#print axioms R0067.Compressed.paths
#check @R0067.Plane.Paths.isPlane
#print axioms R0067.Plane.Paths.isPlane
#check @R0067.Compressed.actual_plane
#print axioms R0067.Compressed.actual_plane
#check @R0067.Compressed.boundary_connected
#print axioms R0067.Compressed.boundary_connected
#check @R0067.Compressed.touch
#print axioms R0067.Compressed.touch
#check @R0067.Compressed.degree
#print axioms R0067.Compressed.degree
#check @PlanarSeparator.planar_separator_induce
#print axioms PlanarSeparator.planar_separator_induce
#check @PlanarSeparator.IsSeparation.union_eq
#print axioms PlanarSeparator.IsSeparation.union_eq
#check @PlanarSeparator.IsSeparation.disjoint
#print axioms PlanarSeparator.IsSeparation.disjoint
#check @PlanarSeparator.IsSeparation.not_adj
#print axioms PlanarSeparator.IsSeparation.not_adj
#check @Cutoff.Params
#print axioms Cutoff.Params
#check @Cutoff.limit
#print axioms Cutoff.limit
#check @Cutoff.bound
#print axioms Cutoff.bound
#check @Cutoff.Process
#print axioms Cutoff.Process
#check @Cutoff.Process.freeAt
#print axioms Cutoff.Process.freeAt
#check @Cutoff.Process.CanReach
#print axioms Cutoff.Process.CanReach
#check @Cutoff.Process.drawIn
#print axioms Cutoff.Process.drawIn
#check @Cutoff.Process.time
#print axioms Cutoff.Process.time
#check @Cutoff.Process.lastTime
#print axioms Cutoff.Process.lastTime
#check @Cutoff.Process.short
#print axioms Cutoff.Process.short
#check @Cutoff.Process.Record
#print axioms Cutoff.Process.Record
#check @Cutoff.Process.IsM
#print axioms Cutoff.Process.IsM
#check @Cutoff.KnownOn
#print axioms Cutoff.KnownOn
#check @Cutoff.Valid
#print axioms Cutoff.Valid
#check @Cutoff.CutoffClaim
#print axioms Cutoff.CutoffClaim
#check @Cutoff.MClaim
#print axioms Cutoff.MClaim
#check @Cutoff.Size
#print axioms Cutoff.Size
#check @Cutoff.sizes
#print axioms Cutoff.sizes
#check @Cutoff.Size.scale
#print axioms Cutoff.Size.scale
#check @Cutoff.Size.move
#print axioms Cutoff.Size.move
#check @Cutoff.Size.move_inj
#print axioms Cutoff.Size.move_inj
#check @Cutoff.Size.move_adj
#print axioms Cutoff.Size.move_adj
#check @Cutoff.Size.tile
#print axioms Cutoff.Size.tile
#check @Cutoff.Size.cut_mul
#print axioms Cutoff.Size.cut_mul
#check @Cutoff.Size.width_eq
#print axioms Cutoff.Size.width_eq
#check @Cutoff.Size.piece_div
#print axioms Cutoff.Size.piece_div
#check @Cutoff.Size.tile_coords
#print axioms Cutoff.Size.tile_coords
#check @Cutoff.Size.tile_eq_iff
#print axioms Cutoff.Size.tile_eq_iff
#check @Cutoff.Size.fiber
#print axioms Cutoff.Size.fiber
#check @Cutoff.Size.edge_sum
#print axioms Cutoff.Size.edge_sum
#check @Cutoff.Size.crossings_sum
#print axioms Cutoff.Size.crossings_sum
#check @Cutoff.Size.many
#print axioms Cutoff.Size.many
#check @Cutoff.separate
#print axioms Cutoff.separate
#check @Cutoff.switches
#print axioms Cutoff.switches
#check @Cutoff.region
#print axioms Cutoff.region
#check @Cutoff.safe
#print axioms Cutoff.safe
#check @Cutoff.Describes
#print axioms Cutoff.Describes
#check @Cutoff.spatial
#print axioms Cutoff.spatial
#check @Cutoff.temporal
#print axioms Cutoff.temporal
#check @Cutoff.describe_zero
#print axioms Cutoff.describe_zero
#check @Cutoff.describe
#print axioms Cutoff.describe
#check @Cutoff.Count.candidates
#print axioms Cutoff.Count.candidates
#check @Cutoff.Count.candidates_card
#print axioms Cutoff.Count.candidates_card
#check @Cutoff.families
#print axioms Cutoff.families
#check @Cutoff.families_card
#print axioms Cutoff.families_card
#check @Cutoff.families_small
#print axioms Cutoff.families_small
#check @Cutoff.families_cover
#print axioms Cutoff.families_cover
#check @Cutoff.Cover
#print axioms Cutoff.Cover
#check @Cutoff.geometry
#print axioms Cutoff.geometry
#check @Cutoff.Process.Record.ordered
#print axioms Cutoff.Process.Record.ordered
#check @Cutoff.Process.Record.complete
#print axioms Cutoff.Process.Record.complete
#check @Cutoff.Process.hits
#print axioms Cutoff.Process.hits
#check @Cutoff.Valid.measurable_hits
#print axioms Cutoff.Valid.measurable_hits
#check @Cutoff.Valid.hits_bound
#print axioms Cutoff.Valid.hits_bound
#check @Cutoff.mass_of_many
#print axioms Cutoff.mass_of_many
#check @Cutoff.combine_bound
#print axioms Cutoff.combine_bound
#check @Cutoff.Valid.integrated
#print axioms Cutoff.Valid.integrated
#check @Cutoff.Valid.measurable_lastTime
#print axioms Cutoff.Valid.measurable_lastTime
#check @Cutoff.Valid.measurable_short
#print axioms Cutoff.Valid.measurable_short
#check @Cutoff.bound_le_half
#print axioms Cutoff.bound_le_half
#check @Cutoff.conditional
#print axioms Cutoff.conditional
#check @Cutoff.dichotomy
#print axioms Cutoff.dichotomy
#check @Cutoff.Process.IsM.early_iff_blocked
#print axioms Cutoff.Process.IsM.early_iff_blocked
#check @Cutoff.Process.IsM.early_eq_blocked
#print axioms Cutoff.Process.IsM.early_eq_blocked
#check @Cutoff.Process.IsM.measurable_blocked
#print axioms Cutoff.Process.IsM.measurable_blocked
#check @Cutoff.MClaim.blocked_dichotomy
#print axioms Cutoff.MClaim.blocked_dichotomy
#check @Cutoff.Valid.disclosed_prediction_null
#print axioms Cutoff.Valid.disclosed_prediction_null
#check @Cutoff.Examples.params
#print axioms Cutoff.Examples.params
#check @Cutoff.Examples.inputs
#print axioms Cutoff.Examples.inputs
#check @Cutoff.Examples.sampleM
#print axioms Cutoff.Examples.sampleM
#check @Cutoff.Tests.probability
#print axioms Cutoff.Tests.probability
#check @Cutoff.Tests.branch_mass
#print axioms Cutoff.Tests.branch_mass
#check @Cutoff.Tests.record
#print axioms Cutoff.Tests.record
#check @Cutoff.Tests.valid
#print axioms Cutoff.Tests.valid
#check @Cutoff.Tests.reachable
#print axioms Cutoff.Tests.reachable
#check @Cutoff.Tests.not_M
#print axioms Cutoff.Tests.not_M
#check @Cutoff.Tests.hit_counted
#print axioms Cutoff.Tests.hit_counted
#check @Cutoff.Tests.immediate
#print axioms Cutoff.Tests.immediate
#check @Cutoff.Tests.abandoned_mass
#print axioms Cutoff.Tests.abandoned_mass
#check @Cutoff.Tests.adaptive
#print axioms Cutoff.Tests.adaptive
#check @Cutoff.Tests.in_motion
#print axioms Cutoff.Tests.in_motion
#check @Cutoff.Tests.deadline
#print axioms Cutoff.Tests.deadline
#check @Cutoff.Tests.threshold
#print axioms Cutoff.Tests.threshold
#check @Cutoff.Tests.short_iff
#print axioms Cutoff.Tests.short_iff
#check @Cutoff.Tests.exact_threshold
#print axioms Cutoff.Tests.exact_threshold
#check @Cutoff.cutoff
#print axioms Cutoff.cutoff
#check @Cutoff.corollaryM
#print axioms Cutoff.corollaryM
