import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexFullStarCoordinates
import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexLowSpace

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ComplexStar
open Finset Matrix SupercriticalStar
open scoped InnerProductSpace
variable {n : ℕ}

/-- Full physical complex subspaces include the constant mode. No mean-zero
condition is imposed on the image of a later surface-to-star map. -/
theorem complex_star_low_subspace_dimension (m0 : ℝ) (m κ : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) (u : ℝ)
    (V : Submodule ℂ (Option (Fin n) → ℂ))
    (hV : ∀ a ∈ V, complexStarEnergy κ a ≤ u * complexStarMass m0 m a) :
    Module.finrank ℂ V ≤ starLowCount m0 m κ u + 1 := by
  classical
  let E := complexFullStarEquiv m0 m h0 hm
  let hA := complexMatrix_hermitian (starMatrix_hermitian m0 m κ)
  let J : V →ₗ[ℂ] (({i : Fin n // hA.eigenvalues i ≤ u} → ℂ) × ℂ) := {
    toFun := fun x => (fun i => hA.eigenvectorBasis.repr (E.symm x.val).1 i.val,
      (E.symm x.val).2)
    map_add' := by intros; ext <;> simp
    map_smul' := by intros; ext <;> simp }
  have hinj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    let z := E.symm x.val
    have hc : z.2 = 0 := congrArg Prod.snd hx
    have he : complexFullStarMap m0 m z = x.val := E.apply_symm_apply x.val
    by_contra hn
    have hz : z.1 ≠ 0 := by
      intro hh
      have hzz : z = 0 := Prod.ext hh hc
      have h := he
      rw [hzz, map_zero] at h
      exact hn h.symm
    have hzero (i : Fin n) (hi : hA.eigenvalues i ≤ u) :
        hA.eigenvectorBasis.repr z.1 i = 0 := congrFun (congrArg Prod.fst hx) ⟨i, hi⟩
    have hgt := complex_high_coordinates_energy_gt hA u z.1 hz hzero
    have hv := hV x.val x.property
    rw [← he, complexFullStarMap_energy m0 m κ hm, complexFullStarMap_mass m0 m h0 hm] at hv
    simp only [hc, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hv
    exact (not_lt_of_ge hv) hgt
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  have hc : (univ.filter fun i => hA.eigenvalues i ≤ u).card = starLowCount m0 m κ u := by
    exact complexMatrix_low_count (starMatrix_hermitian m0 m κ) u
  simpa [Module.finrank_prod, Fintype.card_subtype, hc] using hd

/-- Every low eigenmode of the ORIGINAL real star has a genuine complex physical
representative. Together with the literal constant this attains count + 1. -/
theorem complex_star_low_subspace_attains (m0 : ℝ) (m κ : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) (u : ℝ) (hu : 0 ≤ u) :
    ∃ V : Submodule ℂ (Option (Fin n) → ℂ),
      Module.finrank ℂ V = starLowCount m0 m κ u + 1 ∧
      ∀ a ∈ V, complexStarEnergy κ a ≤ u * complexStarMass m0 m a := by
  classical
  let hA := complexMatrix_hermitian (starMatrix_hermitian m0 m κ)
  let S := complexLowSynthesis hA u
  let J : (({i : Fin n // hA.eigenvalues i ≤ u} → ℂ) × ℂ) →ₗ[ℂ]
      (Option (Fin n) → ℂ) :=
    (complexFullStarMap m0 m).comp (S.prodMap (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
  have hinj : Function.Injective J := by
    intro x y hxy
    have hh := complexFullStarMap_injective m0 m h0 hm hxy
    exact Prod.ext (complexLowSynthesis_injective hA u (congrArg Prod.fst hh))
      (show x.2 = y.2 from
        congrArg (fun z : EuclideanSpace ℂ (Fin n) × ℂ => z.2) hh)
  refine ⟨LinearMap.range J, ?_, ?_⟩
  · have hd := LinearMap.finrank_range_of_inj hinj
    have hc : (univ.filter fun i => hA.eigenvalues i ≤ u).card = starLowCount m0 m κ u := by
      exact complexMatrix_low_count (starMatrix_hermitian m0 m κ) u
    simpa [Module.finrank_prod, Fintype.card_subtype, hc] using hd
  · rintro a ⟨x, rfl⟩
    change complexStarEnergy κ (complexFullStarMap m0 m (S x.1, x.2)) ≤
      u * complexStarMass m0 m (complexFullStarMap m0 m (S x.1, x.2))
    rw [complexFullStarMap_energy m0 m κ hm, complexFullStarMap_mass m0 m h0 hm]
    have hs := complexLowSynthesis_energy_le hA u x.1
    have hn : 0 ≤ totalMass m0 m * ‖x.2‖ ^ 2 :=
      mul_nonneg (totalMass_pos m0 m h0 (fun i => (hm i).le)).le (sq_nonneg _)
    exact hs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn) hu)

/-- The exact multiplicity count for any positive physical star, including the
empty leaf family; the removed zero space is precisely the constant orbit. -/
theorem complex_star_positive_count_dimension (m0 : ℝ) (m κ : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) (hκ : ∀ i, 0 < κ i) (u : ℝ) (hu : 0 ≤ u) :
    (∀ V : Submodule ℂ (Option (Fin n) → ℂ),
      (∀ a ∈ V, complexStarEnergy κ a ≤ u * complexStarMass m0 m a) →
        Module.finrank ℂ V ≤ starPositiveCount m0 m κ u + 1) ∧
    ∃ V : Submodule ℂ (Option (Fin n) → ℂ),
      Module.finrank ℂ V = starPositiveCount m0 m κ u + 1 ∧
      ∀ a ∈ V, complexStarEnergy κ a ≤ u * complexStarMass m0 m a := by
  rw [starPositiveCount_eq_low m0 m κ h0 hm hκ]
  exact ⟨fun V hV => complex_star_low_subspace_dimension m0 m κ h0 hm u V hV,
    complex_star_low_subspace_attains m0 m κ h0 hm u hu⟩

end WP.V5.Spectral.ComplexStar
