import Papers.WP.Proof.Local.GenuineCutModuli.ParabolicFrameOrientation
import Papers.WP.Proof.Geometry.CuspClassDeformations
import Mathlib.Algebra.Group.Conj

/-! Choose the actual positive primitive generator of a marked cusp.
The sign is invariant under every actual real frame and conjugation. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps

open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- A primitive parabolic with a signed real shift has its positively
oriented primitive generator in the same cyclic subgroup. -/
def positiveParabolicGenerator {G : Type*} [Group G] (p : G) (s : ℝ) : G :=
  if 0 < s then p else p⁻¹

@[simp] theorem map_positiveParabolicGenerator {G H : Type*} [Group G] [Group H]
    (f : G →* H) (p : G) (s : ℝ) :
    f (positiveParabolicGenerator p s) = positiveParabolicGenerator (f p) s := by
  by_cases h : 0 < s <;> simp [positiveParabolicGenerator,h]

/-- The original signed conjugacy alternatives give the ordinary conjugacy
of the two actual positive translations. -/
theorem positive_parabolic_generator_conj_of_sign {G : Type*} [Group G]
    (p q d : G) (s t : ℝ)
    (h : (p = d*q*d⁻¹ ∧ 0 < s*t) ∨ (p = d*q⁻¹*d⁻¹ ∧ s*t < 0)) :
    positiveParabolicGenerator p s = d * positiveParabolicGenerator q t * d⁻¹ := by
  rcases h with ⟨he,hpos⟩ | ⟨he,hneg⟩
  · rcases mul_pos_iff.mp hpos with h | h
    · simp [positiveParabolicGenerator,h.1,h.2,he]
    · rw [positiveParabolicGenerator,positiveParabolicGenerator,
        ite_eq_right h.1.not_gt,ite_eq_right h.2.not_gt,he]
      group
  · rcases mul_neg_iff.mp hneg with h | h
    · rw [positiveParabolicGenerator,positiveParabolicGenerator,
        ite_eq_left h.1,ite_eq_right h.2.not_gt,he]
    · rw [positiveParabolicGenerator,positiveParabolicGenerator,
        ite_eq_right h.1.not_gt,ite_eq_left h.2,he]
      group

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The canonical positive orientation of the original primitive cusp class. -/
def positiveCuspPrimitive (c : ParabolicCuspClass Γ) : Γ :=
  positiveParabolicGenerator (cuspClassPrimitive Γ c).val (cuspClassShift Γ c)

/-- If a supplied original primitive representative names the same
cusp, its positive signed generator agrees up to original conjugacy. -/
theorem positive_cusp_generator_conj_of_class (p q : primitiveParabolics Γ)
    (P Q : SL(2, ℝ)) (s t : ℝ) (ht : t ≠ 0)
    (hP : inFrame P p.val = unipotent s ∨ inFrame P p.val = -unipotent s)
    (hQ : inFrame Q q.val = unipotent t ∨ inFrame Q q.val = -unipotent t)
    (hClass : Quotient.mk (parabolicCuspSetoid Γ) q = Quotient.mk (parabolicCuspSetoid Γ) p) :
    ∃ d : Γ, positiveParabolicGenerator p.val s = d*positiveParabolicGenerator q.val t*d⁻¹ := by
  obtain ⟨d,he | he⟩ := (parabolicCuspClass_eq_iff Γ q p).mp hClass
  · refine ⟨d,positive_parabolic_generator_conj_of_sign p.val q.val d s t (Or.inl ⟨he,?_⟩)⟩
    have h := signed_parabolic_frames_conjugate_same_sign Q P q.val p.val d t s ht hQ hP (congrArg Subtype.val he)
    rwa [mul_comm] at h
  · refine ⟨d,positive_parabolic_generator_conj_of_sign p.val q.val d s t (Or.inr ⟨he,?_⟩)⟩
    have hQ' := signed_parabolic_frame_inverse Q q.val t hQ
    have h := signed_parabolic_frames_conjugate_same_sign Q P (q.val : SL(2, ℝ))⁻¹ p.val d
      (-t) s (neg_ne_zero.mpr ht) hQ' hP (congrArg Subtype.val he)
    rw [neg_mul,mul_comm t s] at h
    exact neg_pos.mp h

end WP.Geometry.HyperbolicCusps
