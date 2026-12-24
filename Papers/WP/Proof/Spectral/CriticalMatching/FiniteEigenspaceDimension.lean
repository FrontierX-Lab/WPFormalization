import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMatching
open Set
open WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped ENNReal
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- No `finrank` of an infinite space is used: finiteness is explicit. -/
theorem extendedDimension_eq_finrank (V : Submodule ℂ H) [FiniteDimensional ℂ V] :
    extendedDimension V = (Module.finrank ℂ V : ℝ≥0∞) := by
  classical
  apply le_antisymm
  · unfold extendedDimension
    refine iSup_le fun k => iSup_le fun hk => ?_
    obtain ⟨v,hv,hmem⟩ := hk
    let w : Fin k → V := fun i => ⟨v i,hmem i⟩
    have hw : LinearIndependent ℂ w := hv.of_comp V.subtype
    have hc : k ≤ Module.finrank ℂ V := by
      simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank
    exact_mod_cast hc
  · let v : Fin (Module.finrank ℂ V) → H := fun i => Module.finBasis ℂ V i
    have hv : LinearIndependent ℂ v :=
      (Module.finBasis ℂ V).linearIndependent.map' V.subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    unfold extendedDimension
    exact le_iSup_of_le (Module.finrank ℂ V) (le_iSup_of_le
      (show ∃ w : Fin (Module.finrank ℂ V) → H,
        LinearIndependent ℂ w ∧ ∀ i, w i ∈ V from
        ⟨v,hv,fun i => (Module.finBasis ℂ V i).property⟩) le_rfl)

/-- Finite orthogonal eigenspace sums retain every multiplicity. -/
theorem finrank_finset_sup_of_pairwise_orthogonal
    {ι : Type v} (s : Finset ι) (V : ι → Submodule ℂ H)
    [∀ i, FiniteDimensional ℂ (V i)]
    (horth : Pairwise fun i j => Submodule.IsOrtho (V i) (V j)) :
    Module.finrank ℂ (s.sup V : Submodule ℂ H) =
      ∑ i ∈ s, Module.finrank ℂ (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ho : Submodule.IsOrtho (V i) (s.sup V) := by
      rw [Finset.sup_eq_iSup]
      simp only [Submodule.isOrtho_iSup_right]
      intro j hj
      exact horth (by aesop)
    have hr := Submodule.finrank_sup_add_finrank_inf_eq (V i) (s.sup V)
    rw [ho.disjoint.eq_bot,finrank_bot,add_zero] at hr
    rw [Finset.sup_insert,Finset.sum_insert hi]
    exact hr.trans (congrArg (fun n => Module.finrank ℂ (V i) + n) ih)

end WP.V5.Stage1.CriticalMatching
