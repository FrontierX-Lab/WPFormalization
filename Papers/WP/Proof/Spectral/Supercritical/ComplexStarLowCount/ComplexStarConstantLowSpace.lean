import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexStarLowCount

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ComplexStar
open Finset Matrix SupercriticalStar
open scoped InnerProductSpace
variable {n : ℕ}

/-- A named genuine synthesis of the entire low spectral space PLUS the
literal constant. The matrix and full-vertex map are the frozen originals. -/
def complexFullLowStarSynthesis (m0 : ℝ) (m κ : Fin n → ℝ) (u : ℝ) :
    (({i : Fin n //
      (complexMatrix_hermitian (starMatrix_hermitian m0 m κ)).eigenvalues i ≤ u} → ℂ) × ℂ) →ₗ[ℂ]
      (Option (Fin n) → ℂ) :=
  (complexFullStarMap m0 m).comp
    ((complexLowSynthesis (complexMatrix_hermitian (starMatrix_hermitian m0 m κ)) u).prodMap
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ))

lemma complexFullLowStarSynthesis_injective (m0 : ℝ) (m κ : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) (u : ℝ) :
    Function.Injective (complexFullLowStarSynthesis m0 m κ u) := by
  intro x y he
  have hh := complexFullStarMap_injective m0 m h0 hm he
  exact Prod.ext
    (complexLowSynthesis_injective _ u (congrArg Prod.fst hh))
    (show x.2 = y.2 from congrArg (fun z : EuclideanSpace ℂ (Fin n) × ℂ => z.2) hh)

lemma complexFullLowStarSynthesis_constant (m0 : ℝ) (m κ : Fin n → ℝ) (u : ℝ) (c : ℂ) :
    complexFullLowStarSynthesis m0 m κ u (0, c) = fun _ => c := by
  change (fun v => complexStarRepresentative m0 m
    (complexLowSynthesis (complexMatrix_hermitian (starMatrix_hermitian m0 m κ)) u 0) v + c) = _
  rw [map_zero, map_zero]
  simp only [Pi.zero_apply, zero_add]

/-- The selected physical low space explicitly contains constant 1. It is
finite-dimensional by its genuine finite synthesis, not by a finrank numeral. -/
theorem complex_star_low_subspace_with_constant (m0 : ℝ) (m κ : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) (u : ℝ) (hu : 0 ≤ u) :
    ∃ V : Submodule ℂ (Option (Fin n) → ℂ),
      FiniteDimensional ℂ V ∧ (fun _ => (1 : ℂ)) ∈ V ∧
      Module.finrank ℂ V = starLowCount m0 m κ u + 1 ∧
      ∀ a ∈ V, complexStarEnergy κ a ≤ u * complexStarMass m0 m a := by
  classical
  let hA := complexMatrix_hermitian (starMatrix_hermitian m0 m κ)
  let J := complexFullLowStarSynthesis m0 m κ u
  refine ⟨LinearMap.range J, inferInstance, ?_, ?_, ?_⟩
  · exact ⟨(0, 1), complexFullLowStarSynthesis_constant m0 m κ u 1⟩
  · have hd := LinearMap.finrank_range_of_inj
      (complexFullLowStarSynthesis_injective m0 m κ h0 hm u)
    have hc : (univ.filter fun i => hA.eigenvalues i ≤ u).card = starLowCount m0 m κ u := by
      exact complexMatrix_low_count (starMatrix_hermitian m0 m κ) u
    simpa [Module.finrank_prod, Fintype.card_subtype, hc] using hd
  · rintro a ⟨x, rfl⟩
    change complexStarEnergy κ (complexFullStarMap m0 m
      (complexLowSynthesis hA u x.1, x.2)) ≤
        u * complexStarMass m0 m (complexFullStarMap m0 m (complexLowSynthesis hA u x.1, x.2))
    rw [complexFullStarMap_energy m0 m κ hm, complexFullStarMap_mass m0 m h0 hm]
    have hs := complexLowSynthesis_energy_le hA u x.1
    have hn : 0 ≤ totalMass m0 m * ‖x.2‖ ^ 2 :=
      mul_nonneg (totalMass_pos m0 m h0 (fun i => (hm i).le)).le (sq_nonneg _)
    exact hs.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn) hu)

theorem complex_star_positive_subspace_with_constant (m0 : ℝ) (m κ : Fin n → ℝ)
    (h0 : 0 < m0) (hm : ∀ i, 0 < m i) (hκ : ∀ i, 0 < κ i) (u : ℝ) (hu : 0 ≤ u) :
    ∃ V : Submodule ℂ (Option (Fin n) → ℂ),
      FiniteDimensional ℂ V ∧ (fun _ => (1 : ℂ)) ∈ V ∧
      Module.finrank ℂ V = starPositiveCount m0 m κ u + 1 ∧
      ∀ a ∈ V, complexStarEnergy κ a ≤ u * complexStarMass m0 m a := by
  rw [starPositiveCount_eq_low m0 m κ h0 hm hκ]
  exact complex_star_low_subspace_with_constant m0 m κ h0 hm u hu

end WP.V5.Spectral.ComplexStar
