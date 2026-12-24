import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer
import Mathlib.Topology.MetricSpace.Gluing

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial WP.Geometry.HyperbolicGaussBonnet

/-- The actual orientation reversing vertical reflection is a hyperbolic isometry. -/
lemma verticalReflection_isometry : Isometry (fun x : ℍ => UpperHalfPlane.J • x) := by
  apply Isometry.of_dist_eq
  intro x y
  have him (z : ℍ) : (UpperHalfPlane.J • z).im = z.im := by
    change ((UpperHalfPlane.J • z : ℍ) : ℂ).im = z.im
    rw [UpperHalfPlane.coe_J_smul]
    simp
  rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq, him, him,
    UpperHalfPlane.coe_J_smul, UpperHalfPlane.coe_J_smul,
    dist_neg_neg, Complex.dist_conj_conj]

/-- Reflection in this original framed complete geodesic, with its genuine metric. -/
def frameReflection (P : SL(2, ℝ)) : ℍ ≃ᵢ ℍ where
  toFun x := P • (UpperHalfPlane.J • (P⁻¹ • x))
  invFun x := P • (UpperHalfPlane.J • (P⁻¹ • x))
  left_inv x := by
    simp only [inv_smul_smul]
    rw [smul_smul, ← pow_two, UpperHalfPlane.J_sq, one_smul, smul_inv_smul]
  right_inv x := by
    simp only [inv_smul_smul]
    rw [smul_smul, ← pow_two, UpperHalfPlane.J_sq, one_smul, smul_inv_smul]
  isometry_toFun := (isometry_smul ℍ P).comp
    (verticalReflection_isometry.comp (isometry_smul ℍ P⁻¹))

lemma frameReflection_involutive (P : SL(2, ℝ)) : Function.Involutive (frameReflection P) :=
  (frameReflection P).left_inv

lemma frameReflection_coordinate (P : SL(2, ℝ)) (x : ℍ) :
    (P⁻¹ • frameReflection P x).re = -(P⁻¹ • x).re := by
  change (P⁻¹ • (P • (UpperHalfPlane.J • (P⁻¹ • x)))).re = _
  rw [inv_smul_smul]
  change ((UpperHalfPlane.J • (P⁻¹ • x) : ℍ) : ℂ).re = _
  rw [UpperHalfPlane.coe_J_smul]
  simp

lemma frameReflection_fixed_iff (P : SL(2, ℝ)) (x : ℍ) :
    frameReflection P x = x ↔ x ∈ range (conjugateAxis P) := by
  have haxis : x ∈ range (conjugateAxis P) ↔ (P⁻¹ • x).re = 0 := by
    rw [← Axial.Uniqueness.mem_range_axis_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, by simp only [conjugateAxis, inv_smul_smul]⟩
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      simpa only [conjugateAxis, smul_inv_smul] using congrArg (fun y : ℍ => P • y) ht
  rw [haxis]
  constructor
  · intro hx
    have h := frameReflection_coordinate P x
    rw [hx] at h
    linarith
  · intro hx
    change P • (UpperHalfPlane.J • (P⁻¹ • x)) = x
    have hJ : UpperHalfPlane.J • (P⁻¹ • x) = P⁻¹ • x := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_J_smul]
      apply Complex.ext
      · change -(P⁻¹ • x).re = (P⁻¹ • x).re
        rw [hx]
        ring
      · simp
    rw [hJ, smul_inv_smul]

/-- These are the actual two closed hyperbolic halfplanes of the original frame. -/
def frameHalfspace (P : SL(2, ℝ)) (left : Bool) : Set ℍ :=
  if left then {x | (P⁻¹ • x).re ≤ 0} else {x | 0 ≤ (P⁻¹ • x).re}

lemma frameReflection_halfspace (P : SL(2, ℝ)) (left : Bool) (x : ℍ) :
    frameReflection P x ∈ frameHalfspace P left ↔ x ∈ frameHalfspace P (!left) := by
  cases left <;> simp only [frameHalfspace, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.not_true, mem_ofPred_eq, frameReflection_coordinate,
    neg_nonneg, neg_nonpos]

lemma frameReflection_ball (P : SL(2, ℝ)) (z : ℍ)
    (hz : z ∈ range (conjugateAxis P)) (r : ℝ) (x : ℍ) :
    frameReflection P x ∈ ball z r ↔ x ∈ ball z r := by
  have hfix := (frameReflection_fixed_iff P z).mpr hz
  have he : dist (frameReflection P x) z = dist x z := by
    calc
      _ = dist (frameReflection P x) (frameReflection P z) := by rw [hfix]
      _ = dist x z := (frameReflection P).dist_eq x z
  simp only [mem_ball, he]

/-- The two genuine reflected closed halfballs cover the whole ball and meet just on the axis. -/
theorem frameReflection_halfballs (P : SL(2, ℝ)) (z : ℍ)
    (hz : z ∈ range (conjugateAxis P)) (r : ℝ) (left : Bool) :
    (ball z r ∩ frameHalfspace P left) ∪
        frameReflection P '' (ball z r ∩ frameHalfspace P left) = ball z r ∧
      (ball z r ∩ frameHalfspace P left) ∩
        frameReflection P '' (ball z r ∩ frameHalfspace P left) =
          ball z r ∩ range (conjugateAxis P) := by
  have himage (x : ℍ) : x ∈ frameReflection P '' (ball z r ∩ frameHalfspace P left) ↔
      x ∈ ball z r ∧ x ∈ frameHalfspace P (!left) := by
    constructor
    · rintro ⟨y, ⟨hyball, hyhalf⟩, rfl⟩
      refine ⟨(frameReflection_ball P z hz r y).mpr hyball, ?_⟩
      apply (frameReflection_halfspace P (!left) y).mpr
      simpa only [Bool.not_not] using hyhalf
    · rintro ⟨hxball, hxhalf⟩
      exact ⟨frameReflection P x,
        ⟨(frameReflection_ball P z hz r x).mpr hxball,
          (frameReflection_halfspace P left x).mpr hxhalf⟩,
        frameReflection_involutive P x⟩
  have haxis (x : ℍ) : x ∈ range (conjugateAxis P) ↔ (P⁻¹ • x).re = 0 := by
    rw [← Axial.Uniqueness.mem_range_axis_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, by simp only [conjugateAxis, inv_smul_smul]⟩
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      simpa only [conjugateAxis, smul_inv_smul] using congrArg (fun y : ℍ => P • y) ht
  have hcover (x : ℍ) : x ∈ frameHalfspace P left ∨ x ∈ frameHalfspace P (!left) := by
    cases left <;> simp only [frameHalfspace, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, mem_ofPred_eq]
    · exact le_total 0 _
    · exact le_total _ 0
  have hmeet (x : ℍ) : x ∈ frameHalfspace P left ∧ x ∈ frameHalfspace P (!left) ↔
      (P⁻¹ • x).re = 0 := by
    cases left <;> simp only [frameHalfspace, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, mem_ofPred_eq]
    all_goals constructor
    all_goals first
      | rintro ⟨h₁, h₂⟩; linarith
      | intro he; constructor <;> linarith
  constructor
  · ext x
    rw [mem_union, himage]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      rcases hcover x with hl | hr
      · exact Or.inl ⟨hx, hl⟩
      · exact Or.inr ⟨hx, hr⟩
  · ext x
    simp only [mem_inter_iff, himage, haxis]
    constructor
    · rintro ⟨⟨hb, h₁⟩, _, h₂⟩
      exact ⟨hb, (hmeet x).mp ⟨h₁, h₂⟩⟩
    · rintro ⟨hb, he⟩
      exact ⟨⟨hb, ((hmeet x).mpr he).1⟩, hb, ((hmeet x).mpr he).2⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
