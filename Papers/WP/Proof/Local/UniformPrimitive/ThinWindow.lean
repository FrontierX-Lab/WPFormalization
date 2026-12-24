import Papers.WP.Proof.Local.UniformPrimitive.NumericScale

/-! The paper's thin-root cyclic-window conclusion is proved from ordinary
Margulis commutation, displacement propagation and centralizer geometry. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane
namespace WP.V5.Local.UniformPrimitiveProof
open WP.V5.RootedHolonomy WP.V5.ClassicalFuchsian

/-- A genuinely thin root puts every actual bounded-displacement element in
one cyclic subgroup. This is DEDUCED using displacement propagation and the
classical self-normalizing centralizer, not supplied as a new interface. -/
theorem thin_window_cyclic (mu : ℝ) (hmu : 0 < mu)
    (Γ : Subgroup G) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hMarg : ∀ a ∈ Γ, ∀ b ∈ Γ,
      dist UpperHalfPlane.I (a • UpperHalfPlane.I) < 2 * mu →
      dist UpperHalfPlane.I (b • UpperHalfPlane.I) < 2 * mu → Commute a b)
    (R : ℝ) (a : G) (ha : a ∈ Γ) (hne : a ≠ 1)
    (hsmall : dist UpperHalfPlane.I (a • UpperHalfPlane.I) < 2 * thinScale mu R) :
    ∃ c : G, c ∈ Γ ∧ ∀ b ∈ Γ,
      dist UpperHalfPlane.I (b • UpperHalfPlane.I) ≤ R → b ∈ Subgroup.zpowers c := by
  obtain ⟨c, hc, _, hcentral⟩ := exists_cyclic_centralizer Γ a ha hne
  refine ⟨c, hc, ?_⟩
  intro b hb hbound
  apply (hcentral b hb).mp
  have haμ : dist UpperHalfPlane.I (a • UpperHalfPlane.I) < 2 * mu := by
    linarith [thinScale_lt_margulis mu hmu R]
  have hconj : dist UpperHalfPlane.I ((b * a * b⁻¹) • UpperHalfPlane.I) <
      2 * mu := by
    have he : dist UpperHalfPlane.I ((b * a * b⁻¹) • UpperHalfPlane.I) =
        dist (b⁻¹ • UpperHalfPlane.I) (a • (b⁻¹ • UpperHalfPlane.I)) := by
      rw [← (isometry_smul ℍ b⁻¹).dist_eq]
      simp only [mul_smul, inv_smul_smul]
    rw [he]
    have hprop := sinh_displacement_le Γ a ha hne UpperHalfPlane.I
      (b⁻¹ • UpperHalfPlane.I)
    have hbnd : dist UpperHalfPlane.I (b⁻¹ • UpperHalfPlane.I) ≤ R := by
      rwa [displacement_inv]
    have hsnonneg : 0 ≤ Real.sinh (dist UpperHalfPlane.I (a • UpperHalfPlane.I) / 2) :=
      Real.sinh_nonneg_iff.mpr (by positivity)
    have h₁ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbnd) hsnonneg
    have h₂ := mul_lt_mul_of_pos_left
      (Real.sinh_lt_sinh.mpr (show dist UpperHalfPlane.I (a • UpperHalfPlane.I) / 2 <
        thinScale mu R by linarith)) (Real.exp_pos R)
    have hlt := hprop.trans_lt ((h₁.trans_lt h₂).trans (exp_mul_sinh_thinScale_lt mu hmu R))
    have := Real.sinh_lt_sinh.mp hlt
    linarith
  have hcΓ : b * a * b⁻¹ ∈ Γ := Γ.mul_mem (Γ.mul_mem hb ha) (Γ.inv_mem hb)
  have hcomm := hMarg a ha (b * a * b⁻¹) hcΓ haμ hconj
  exact commute_of_commute_conjugate Γ a b ha hne hb hcomm


end WP.V5.Local.UniformPrimitiveProof
