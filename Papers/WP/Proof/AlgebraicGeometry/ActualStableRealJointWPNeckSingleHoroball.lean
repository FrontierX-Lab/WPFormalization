import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTransferDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingLabelled
import Papers.WP.Proof.Geometry.PrimitiveTailFrontier

/-! A connected patch in the thin parabolic region stays in a single lifted horoball. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicDirichlet Axial Axial.Classification Axial.AxisClassification
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
variable {Γ Λ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

theorem displacement_preconnected (a : Γ) (ha : a ∈ primitiveParabolics Γ)
    {r : ℝ} (hr : 0 < r) : IsPreconnected (displacementRegion a r) := by
  obtain ⟨P, q, _, hq⟩ := exists_nonzero_parabolic_frame Γ a ha
  rw [displacementRegion_horoball P a q r hr hq]
  refine IsPreconnected.image ?_ _ (continuous_const_smul P).continuousOn
  rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image]
  let L := |q| / (2 * Real.sinh r)
  have hL : 0 ≤ L := div_nonneg (abs_nonneg _) (mul_nonneg (by norm_num)
    (Real.sinh_pos_iff.mpr hr).le)
  have he : ((↑) : ℍ → ℂ) '' horoball q r = {z : ℂ | L < z.im} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, hL.trans_lt hz⟩, hz, rfl⟩
  rw [he]
  exact (convex_halfSpace_gt Complex.imLm.isLinear L).isPreconnected

theorem one_horoball {r : ℝ} (hr : r ≤ 1 / 4) {K : Set ℍ} (hc : IsPreconnected K)
    (ht : ∀ w ∈ K, OrbitSurface.projection Γ w ∈ parabolicThinPart Γ r)
    (z : ℍ) (hz : z ∈ K) :
    ∃ a : Γ, a ∈ primitiveParabolics Γ ∧ K ⊆ displacementRegion a r := by
  obtain ⟨a, ha, hza⟩ := exists_primitive_small_mover_at_lift Γ r z (ht z hz)
  let V := {w : ℍ | ∃ b : Γ, b ∈ primitiveParabolics Γ ∧ b ≠ a ∧ b ≠ a⁻¹ ∧
    w ∈ displacementRegion b r}
  have ho : IsOpen V := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro w ⟨b, hb, he, hi, hw⟩
    exact ⟨_, fun _ h => ⟨b, hb, he, hi, h⟩, isOpen_displacementRegion b r, hw⟩
  have hdis : Disjoint (displacementRegion a r) V := by
    rw [disjoint_left]
    rintro w hw ⟨b, hb, he, hi, hw'⟩
    have hd : 2 * r ≤ 1 / 2 := by linarith
    have H := deck_commute_of_small_displacement Γ a b w (lt_of_lt_of_le hw hd)
      (lt_of_lt_of_le hw' hd)
    exact (primitive_parabolic_eq_or_inv_of_commute Γ a b ha.1 ha.2.1 ha.2.2
      hb.1 hb.2.2 H).elim he hi
  refine ⟨a, ha, hc.subset_left_of_subset_union (isOpen_displacementRegion a r) ho
    hdis ?_ ⟨z, hz, hza⟩⟩
  intro w hw
  obtain ⟨b, hb, hwb⟩ := exists_primitive_small_mover_at_lift Γ r w (ht w hw)
  by_cases he : b = a
  · exact .inl (he ▸ hwb)
  by_cases hi : b = a⁻¹
  · rw [hi, Subgroup.coe_inv, displacementRegion_inv] at hwb
    exact .inl hwb
  exact .inr ⟨b, hb, he, hi, hwb⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
