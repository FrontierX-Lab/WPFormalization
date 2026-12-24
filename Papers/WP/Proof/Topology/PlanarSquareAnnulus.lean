import Papers.WP.Proof.Topology.PlanarAnnulusDecomposition

noncomputable section
open Metric Set Schoenflies

namespace WP.Topology.PlanarSquareAnnulus

lemma continuous_supNorm : Continuous Plane.supNorm :=
  ((Plane.continuous_coord 0).abs).max ((Plane.continuous_coord 1).abs)

lemma supNorm_smul_nonneg (r : ℝ) (hr : 0 ≤ r) (z : Plane) :
    Plane.supNorm (r • z) = r * Plane.supNorm z := by
  change max |r * z 0| |r * z 1| = r * max |z 0| |z 1|
  rw [abs_mul,abs_mul,abs_of_nonneg hr,mul_max_of_nonneg _ _ hr]

abbrev Shell := {z : Plane // 1 ≤ Plane.supNorm z ∧ Plane.supNorm z ≤ 2}

def squareAnnulus : (modelCurve × unitInterval) ≃ₜ Shell where
  toFun p := ⟨(1 + p.2.val) • p.1.val, by
    have ht : 0 ≤ 1 + p.2.val := by linarith [p.2.property.1]
    rw [supNorm_smul_nonneg _ ht, show Plane.supNorm p.1.val = 1 from p.1.property, mul_one]
    exact ⟨by linarith [p.2.property.1],by linarith [p.2.property.2]⟩⟩
  invFun z :=
    (⟨(Plane.supNorm z.val)⁻¹ • z.val, by
      have hn : 0 < Plane.supNorm z.val := lt_of_lt_of_le zero_lt_one z.property.1
      change Plane.supNorm _ = 1
      rw [supNorm_smul_nonneg _ (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']⟩,
     ⟨Plane.supNorm z.val - 1,by constructor <;> linarith [z.property.1,z.property.2]⟩)
  left_inv p := by
    have ht : 0 < 1 + p.2.val := by linarith [p.2.property.1]
    have hz : Plane.supNorm p.1.val = 1 := p.1.property
    apply Prod.ext
    · apply Subtype.ext
      change (Plane.supNorm ((1 + p.2.val) • p.1.val))⁻¹ • ((1 + p.2.val) • p.1.val) = _
      rw [supNorm_smul_nonneg _ ht.le, hz, mul_one, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    · apply Subtype.ext
      change Plane.supNorm ((1 + p.2.val) • p.1.val) - 1 = _
      rw [supNorm_smul_nonneg _ ht.le, hz, mul_one]
      ring
  right_inv z := by
    have hn : 0 < Plane.supNorm z.val := lt_of_lt_of_le zero_lt_one z.property.1
    apply Subtype.ext
    change (1 + (Plane.supNorm z.val - 1)) • ((Plane.supNorm z.val)⁻¹ • z.val) = _
    have hs : 1 + (Plane.supNorm z.val - 1) = Plane.supNorm z.val := by ring
    rw [hs,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((continuous_supNorm.comp continuous_subtype_val).inv₀
        (fun z => ne_of_gt (lt_of_lt_of_le zero_lt_one z.property.1))).smul continuous_subtype_val
    · apply Continuous.subtype_mk
      exact (continuous_supNorm.comp continuous_subtype_val).sub continuous_const

@[simp] theorem squareAnnulus_coe (z : modelCurve) (t : unitInterval) :
    (squareAnnulus (z,t)).val = (1 + t.val) • z.val := rfl

@[simp] theorem squareAnnulus_zero (z : modelCurve) : (squareAnnulus (z,0)).val = z.val := by simp

@[simp] theorem squareAnnulus_one (z : modelCurve) : (squareAnnulus (z,1)).val = (2 : ℝ) • z.val := by
  norm_num

theorem squareAnnulus_range : Set.range (fun p => (squareAnnulus p).val) =
    Plane.closedSquare 0 2 \ Plane.openSquare 0 1 := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    have hz := (squareAnnulus p).property
    simpa only [Plane.closedSquare,Plane.openSquare,Plane.supDist,sub_zero,mem_ofPred_eq,
      mem_sdiff,not_lt,and_comm] using hz
  · intro hz
    have hz' : 1 ≤ Plane.supNorm z ∧ Plane.supNorm z ≤ 2 := by
      simpa only [Plane.closedSquare,Plane.openSquare,Plane.supDist,sub_zero,mem_ofPred_eq,
        mem_sdiff,not_lt,and_comm] using hz
    obtain ⟨p,hp⟩ := squareAnnulus.surjective ⟨z,hz'⟩
    exact ⟨p,congrArg (fun z : Shell => z.val) hp⟩

end WP.Topology.PlanarSquareAnnulus
