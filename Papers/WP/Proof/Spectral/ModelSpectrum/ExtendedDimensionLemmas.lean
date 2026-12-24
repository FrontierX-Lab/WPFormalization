import Papers.WP.Proof.Spectral.V5UnboundedSpectrum

/-! Genuine elementary extended-dimension consequences, meaningful before
finite dimensionality. No finrank-of-infinite-space shortcut is used. -/
noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.Spectral.FunnelSmallSpectrumProof
open WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped ENNReal

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma extendedDimension_mono {V W : Submodule ℂ H} (h : V≤W) :
    extendedDimension V≤extendedDimension W := by
  unfold extendedDimension
  refine iSup_le fun k=>iSup_le fun hV=>?_ 
  obtain ⟨v,hi,hmem⟩ := hV
  exact le_iSup_of_le k (le_iSup_of_le
    (show ∃ w : Fin k→H,LinearIndependent ℂ w ∧ ∀ i,w i∈W from
      ⟨v,hi,fun i=>h (hmem i)⟩) le_rfl)

lemma one_le_extendedDimension_of_ne_bot (V : Submodule ℂ H) (hV : V≠⊥) :
    1≤extendedDimension V := by
  have hex : ∃ v : H,v∈V ∧ v≠0 := by
    by_contra hn
    apply hV
    apply le_antisymm
    · intro v hv
      have hz : v=0 := by
        by_contra hz
        exact hn ⟨v,hv,hz⟩
      simpa only [Submodule.mem_bot] using hz
    · exact bot_le
  obtain ⟨v,hv,hne⟩ := hex
  have hi : LinearIndependent ℂ (fun _ : Fin 1=>v) := linearIndependent_unique_iff.mpr hne
  unfold extendedDimension
  exact le_iSup_of_le 1 (le_iSup_of_le
    (show ∃ w : Fin 1→H,LinearIndependent ℂ w ∧ ∀ i,w i∈V from
      ⟨fun _=>v,hi,fun _=>hv⟩) (by norm_num))

lemma extendedDimension_eq_one (V : Submodule ℂ H) (hV : V≠⊥)
    (hdim : extendedDimension V≤1) : extendedDimension V=1 :=
  le_antisymm hdim (one_le_extendedDimension_of_ne_bot V hV)

lemma multiplicity_eq_one (A : H→ₗ.[ℂ]H) (lam : ℝ) (h : IsEigenvalue A lam)
    (hdim : extendedDimension (eigenspace A lam)≤1) : multiplicity A lam=1 :=
  extendedDimension_eq_one (eigenspace A lam) h hdim

lemma eigenspace_le_subquarter_span (A : H→ₗ.[ℂ]H) (lam : ℝ) (hlam : lam≤1/4) :
    eigenspace A lam≤⨆ t : {r : ℝ // r≤1/4},eigenspace A t.val :=
  le_iSup (fun t : {r : ℝ // r≤1/4}=>eigenspace A t.val) ⟨lam,hlam⟩

end WP.V5.Spectral.FunnelSmallSpectrumProof
