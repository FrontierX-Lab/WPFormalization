import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceFormula

/-! The total area in exact disk coordinates counts the logarithmic canonical degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
namespace Surface
namespace Genus
open Vertical Deligne.Sections Deligne.Graph

open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Liouville Physical.Liouville.Puncture Physical.Boundary
open WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.Representation
open Pieces.Moving Pieces.Moving.FibreIntegral MeasureTheory Set InnerProductSpace Laplacian
open scoped Real

variable {g n m : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily K₀ g n} [Smooth C.prestable.projection]
    {R : CofiniteSurfaceGroup} {P : FN.PeripheralSystem R.val m}
    (ρ : MarkedRepresentation P 0)
    (K : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage ρ))
    (D : Disk C.prestable.projection) {z : ℂ}
attribute [local instance] Deligne.Adjunction.separated
local notation "M" => Deligne.Adjunction.atlas C
local notation "W" q:max => ActualRelativeCanonicalModuleFrame.originalOpen (M q)
local notation "φ" D:max => areaLog (K ∘ parametrization hr D)

variable {j : C.prestable.curve} (B : SignedDegree.Differential (Deligne.Adjunction.atlas C) j)
local notation "ψ" D:max => (logValue (value D j) - φ D)

variable (S : System (Drop.forget hr) C) (hs : S.Isolates (sites ρ K B))

include hs in
theorem cancellation :
    (∑ i, ∫ z, (ψ (S.disk i)) z * Plane.dd (S.weight i i) z) = 0 := by
  refine Drop.weight_cancel S.cover (fun i => ψ (S.disk i))
    (fun i => (disk_formula ρ K B S hs i).1) ?_
  intro a b
  filter_upwards [no_origin] with z hn hz
  obtain ⟨ha, hb, he⟩ := S.changes a b hz
  have ht := ball_subset_closedBall ha
  exact norm_move ρ K (S.disk a) (S.disk b) ha hb he
    (fun i hi => hn (hs a z ht (Or.inr ⟨i, hi.symm⟩)))
    (away_frame (S.disk a) hr B ha fun i hi => hn (hs a z ht (Or.inl ⟨i, hi.symm⟩)))

include hs in
theorem disk_sum :
    (∑ i, ∫ z, S.weight i i z * Real.exp ((φ (S.disk i)) z)) =
      (2 * (g : ℝ) - 2 + m) * π := by
  apply (div_eq_iff Real.pi_ne_zero).mp
  rw [Finset.sum_div]
  simp_rw [fun i => (disk_formula ρ K B S hs i).2]
  rw [Finset.sum_add_distrib, cancellation ρ K B S hs, total_order ρ K B S hs, zero_add]

theorem degree_area :
    ∃ S : System (Drop.forget hr) C,
      (∑ i, ∫ z, S.weight i i z * Real.exp ((φ (S.disk i)) z)) =
        (2 * (g : ℝ) - 2 + m) * π := by
  obtain ⟨j, ⟨A⟩⟩ := Orders.differential (C := C)
  have hf : (sites ρ K A).Finite := (finite_range _).union (finite_range _)
  obtain ⟨T, ht⟩ := System.exists_isolating hr (Drop.forget hr) C (Collision.dimension_succ hr)
    (atlas hr) (atlas (Collision.stable_succ hr)) hf
  exact ⟨T, disk_sum ρ K A T ht⟩

end Genus
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
