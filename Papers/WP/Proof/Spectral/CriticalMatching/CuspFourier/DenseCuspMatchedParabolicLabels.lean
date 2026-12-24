import Papers.WP.Proof.Geometry.ActualParabolicRoot
import Papers.WP.Proof.Geometry.ParabolicPowerFrame
import Papers.WP.Proof.Geometry.ActualParabolicCuspClasses

/-! The actual one-to-one cusp label readout from an old frontier loop's
monodromy and its nontrivial parabolic powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] in
/-- Every nonzero integer power of the true parabolic monodromy is
nontrivial and parabolic on the original quotient. -/
theorem actual_parabolic_zpow_nontrivial
    (a : Γ) (ha : a ≠ 1) (hTrace : |Matrix.trace (a : SL(2, ℝ)).val| = 2)
    (n : ℤ) (hn : n ≠ 0) :
    a ^ n ≠ 1 ∧ |Matrix.trace ((a ^ n : Γ) : SL(2, ℝ)).val| = 2 := by
  obtain ⟨P, q, hForm⟩ := exists_signed_unipotent_frame (a : SL(2, ℝ)) hTrace
  let z := UpperHalfPlane.I
  have hq : q ≠ 0 := by
    intro h
    have he := cuspCoordinates_smul P (a : SL(2, ℝ)) q hForm z
    rw [h, add_zero] at he
    have hMove := (cuspCoordinates P).injective
      (show cuspCoordinates P ((a : SL(2, ℝ)) • z) = cuspCoordinates P z from by simpa using he)
    exact ha (IsCancelSMul.eq_one_of_smul (by exact hMove : a • z = z))
  constructor
  · intro he
    have hShift := congrArg Prod.fst (cuspCoordinates_zpow P (a : SL(2, ℝ)) q hForm n z)
    have hA : (a : SL(2, ℝ)) ^ n = 1 := by
      exact (Subgroup.coe_zpow Γ a n).symm.trans (congrArg Subtype.val he)
    rw [hA, one_smul] at hShift
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have heq : (cuspCoordinates P z).1 = (cuspCoordinates P z).1 + (n : ℝ) * q := hShift
    exact mul_ne_zero hnR hq (add_eq_left.mp heq.symm)
  · rw [Subgroup.coe_zpow, ← trace_inFrame P ((a : SL(2, ℝ)) ^ n)]
    exact signed_unipotent_abs_trace _ _ (signed_inFrame_zpow_in_cusp_frame P _ q hq hForm n)

private theorem parabolic_centralizer_commutes
    (c : Γ) (hc : c ≠ 1) (hTrace : |Matrix.trace (c : SL(2, ℝ)).val| = 2)
    (a b : Γ) (ha : Commute a c) (hb : Commute b c) : Commute a b := by
  obtain ⟨g, _, _, _, _, _, hCentralizer⟩ := exists_actual_parabolic_root Γ c hc hTrace
  obtain ⟨n, rfl⟩ := (hCentralizer a).mp ha
  obtain ⟨m, rfl⟩ := (hCentralizer b).mp hb
  exact ((Commute.refl g).zpow_left n).zpow_right m

/-- When a genuine parabolic return is a power of the old frontier's
actual deck endpoint, this endpoint is itself nontrivial parabolic. -/
theorem actual_parabolic_of_nontrivial_zpow
    (b : Γ) (n : ℤ) (hNon : b ^ n ≠ 1)
    (hTrace : |Matrix.trace ((b ^ n : Γ) : SL(2, ℝ)).val| = 2) :
    b ≠ 1 ∧ |Matrix.trace (b : SL(2, ℝ)).val| = 2 := by
  have hb : b ≠ 1 := fun h => hNon (by simp [h])
  obtain ⟨g, m, _, hg, hgTrace, _, hCentralizer⟩ :=
    exists_actual_parabolic_root Γ (b ^ n) hNon hTrace
  have hgNon : g ≠ 1 := fun h => hNon (by simp [hg, h])
  obtain ⟨k, hk⟩ := (hCentralizer b).mp ((Commute.refl b).zpow_right n)
  have hkNon : k ≠ 0 := fun h => hb (by simp [hk, h])
  refine ⟨hb, ?_⟩
  rw [hk]
  exact (actual_parabolic_zpow_nontrivial Γ g hgNon hgTrace k hkNon).2

/-- Two distinct primitives cannot use the same old parabolic frontier
label. The nontrivial observed powers occur in one genuine cyclic
centralizer, so the original unoriented cusp classes are equal. -/
theorem actual_primitive_cusp_class_eq_of_old_powers
    (a b : primitiveParabolics Γ) (c : Γ) (n m u v : ℤ)
    (hn : n ≠ 0) (hu : u ≠ 0)
    (ha : a.val ^ n = c ^ m) (hb : b.val ^ u = c ^ v) :
    (Quotient.mk (parabolicCuspSetoid Γ) a : ParabolicCuspClass Γ) =
      Quotient.mk (parabolicCuspSetoid Γ) b := by
  have hp := actual_parabolic_zpow_nontrivial Γ a.val a.property.1 a.property.2.1 n hn
  have hq := actual_parabolic_zpow_nontrivial Γ b.val b.property.1 b.property.2.1 u hu
  have hOld := actual_parabolic_of_nontrivial_zpow Γ c m (ha ▸ hp.1) (ha ▸ hp.2)
  have haC : Commute a.val c :=
    parabolic_centralizer_commutes Γ (c ^ m) (ha ▸ hp.1) (ha ▸ hp.2) a.val c
      (ha ▸ (Commute.refl a.val).zpow_right n) ((Commute.refl c).zpow_right m)
  have hbC : Commute b.val c :=
    parabolic_centralizer_commutes Γ (c ^ v) (hb ▸ hq.1) (hb ▸ hq.2) b.val c
      (hb ▸ (Commute.refl b.val).zpow_right u) ((Commute.refl c).zpow_right v)
  have hComm := parabolic_centralizer_commutes Γ c hOld.1 hOld.2 a.val b.val haC hbC
  have he := primitive_parabolic_eq_or_inv_of_commute Γ a.val b.val
    a.property.1 a.property.2.1 a.property.2.2 b.property.1 b.property.2.2 hComm
  apply (parabolicCuspClass_eq_iff Γ a b).mpr
  rcases he with h | h
  · exact ⟨1, Or.inl (by simpa using h)⟩
  · exact ⟨1, Or.inr (by simpa using h)⟩

end WP.V5.Stage1.DenseCuspZero
