import Papers.WP.Proof.Geometry.ActualFiniteCutMetricDoubleStructure
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

lemma frame_axis_iff (P : SL(2, ℝ)) (y : ℍ) :
    y ∈ range (conjugateAxis P) ↔ (P⁻¹ • y).re = 0 := by
  rw [← Axial.Uniqueness.mem_range_axis_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp only [conjugateAxis, inv_smul_smul]⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    simpa only [conjugateAxis, smul_inv_smul] using congrArg (fun x : ℍ => P • x) ht

lemma reflected_distance_to_axis (P : SL(2, ℝ)) (a w : ℍ)
    (hw : w ∈ range (conjugateAxis P)) : dist (frameReflection P a) w = dist a w := by
  have hfix := (frameReflection_fixed_iff P w).mpr hw
  calc
    _ = dist (frameReflection P a) (frameReflection P w) := by rw [hfix]
    _ = dist a w := (frameReflection P).dist_eq a w

/-- Genuine real geodesic and IVT crossing, retaining equal points and axis endpoints. -/
theorem exists_axis_crossing_distance (P : SL(2, ℝ)) (a b : ℍ)
    (hopposite : (P⁻¹ • a).re * (P⁻¹ • b).re ≤ 0) :
    ∃ w : ℍ, w ∈ range (conjugateAxis P) ∧ dist a w + dist w b = dist a b := by
  obtain ⟨γ, hγ, ⟨s, hs⟩, ⟨t, ht⟩, _hchord⟩ := kleinSegment_isometric_line a b
  let f : ℝ → ℝ := fun u => (P⁻¹ • γ u).re
  have hγc := hγ.continuous
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hprod : f s * f t ≤ 0 := by simpa only [f, hs, ht] using hopposite
  have hzero : 0 ∈ uIcc (f s) (f t) := by
    rw [mem_uIcc]
    rcases mul_nonpos_iff.mp hprod with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₂, h₁⟩
    · exact Or.inl ⟨h₁, h₂⟩
  obtain ⟨u, hu, hfu⟩ := intermediate_value_uIcc hf.continuousOn hzero
  refine ⟨γ u, (frame_axis_iff P _).mpr hfu, ?_⟩
  rw [← hs, ← ht, hγ.dist_eq, hγ.dist_eq, hγ.dist_eq]
  exact dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp
    (by simpa only [segment_eq_uIcc] using hu))

/-- The actual reflected distance has a true axis witness and a lower bound at EVERY axis point. -/
theorem same_halfspace_reflected_distance (P : SL(2, ℝ)) (left : Bool) (a b : ℍ)
    (ha : a ∈ frameHalfspace P left) (hb : b ∈ frameHalfspace P left) :
    ∃ w : ℍ, w ∈ range (conjugateAxis P) ∧
      dist a w + dist b w = dist a (frameReflection P b) ∧
      ∀ z ∈ range (conjugateAxis P),
        dist a (frameReflection P b) ≤ dist a z + dist b z := by
  have hprod : 0 ≤ (P⁻¹ • a).re * (P⁻¹ • b).re := by
    cases left <;> simp only [frameHalfspace, Bool.false_eq_true, ↓reduceIte,
      mem_ofPred_eq] at ha hb
    · exact mul_nonneg ha hb
    · exact mul_nonneg_of_nonpos_of_nonpos ha hb
  have hopposite : (P⁻¹ • a).re * (P⁻¹ • frameReflection P b).re ≤ 0 := by
    rw [frameReflection_coordinate]
    nlinarith only [hprod]
  obtain ⟨w, hw, he⟩ := exists_axis_crossing_distance P a (frameReflection P b) hopposite
  have hd (z : ℍ) (hz : z ∈ range (conjugateAxis P)) :
      dist z (frameReflection P b) = dist b z := by
    rw [dist_comm, reflected_distance_to_axis P b z hz]
  refine ⟨w, hw, ?_, ?_⟩
  · rwa [hd w hw] at he
  · intro z hz
    simpa only [hd z hz] using dist_triangle a z (frameReflection P b)

end WP.Geometry.HyperbolicModel.ConvexDomain
