import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation

/-! Single-element actual SL normal forms only. These do not lift an entire
PSL subgroup and do not use an SL subgroup free-action assumption. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ParabolicCut
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

def smallRegion (g : PSL2) (e : ℝ) : Set ℍ := {z | dist z (g • z) < 2*e}

theorem sl_trace_two_region (A : SL(2, ℝ)) (ht : |Matrix.trace A.val| = 2)
    (e : ℝ) (he : 0 < e) :
    (displacementRegion A e).Nonempty ∧ IsPreconnected (displacementRegion A e) := by
  obtain ⟨P, q, hform⟩ := exists_signed_unipotent_frame A ht
  have hset := displacementRegion_horoball P A q e he hform
  have hc : 0 ≤ |q| / (2 * Real.sinh e) :=
    div_nonneg (abs_nonneg q) (mul_nonneg (by norm_num) (Real.sinh_pos_iff.mpr he).le)
  let z : ℍ := ⟨⟨0, |q| / (2 * Real.sinh e) + 1⟩, by dsimp; linarith⟩
  have hz : z ∈ horoball q e := by
    change |q| / (2 * Real.sinh e) < z.im
    dsimp [z]
    linarith
  refine ⟨?_, ?_⟩
  · rw [hset]
    exact ⟨P • z, z, hz, rfl⟩
  · by_cases hq : q = 0
    · have hh : horoball q e = univ := by
        ext x
        simp [hq, horoball, x.im_pos]
      rw [hset, hh]
      exact isPreconnected_univ.image _ (continuous_const_smul P).continuousOn
    · exact WP.Geometry.HyperbolicModel.FiniteCut.parabolic_displacement_preconnected
        P A q e hq he hform

theorem smallRegion_trace_two (g : PSL2)
    (ht : ∃ A : SL(2, ℝ), (QuotientGroup.mk A : PSL2) = g ∧ |Matrix.trace A.val| = 2)
    (e : ℝ) (he : 0 < e) :
    (smallRegion g e).Nonempty ∧ IsPreconnected (smallRegion g e) := by
  obtain ⟨A, rfl, hA⟩ := ht
  simpa only [smallRegion, displacementRegion, mk_smul] using sl_trace_two_region A hA e he

theorem smallRegion_invariant (g : PSL2) (e : ℝ) (z : ℍ) :
    g • z ∈ smallRegion g e ↔ z ∈ smallRegion g e := by
  change dist (g • z) (g • (g • z)) < 2*e ↔ _
  rw [(isometry_smul ℍ g).dist_eq]
  rfl

end WP.V5.Local.ParabolicCut
