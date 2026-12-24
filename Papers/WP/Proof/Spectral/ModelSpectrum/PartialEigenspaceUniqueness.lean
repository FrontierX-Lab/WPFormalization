import Papers.WP.Proof.Spectral.ModelSpectrum.ExtendedDimensionLemmas

/-! Elementary actual-domain eigenspace algebra. Every conclusion follows
from genuine extended-dimension bounds, with no spectral theorem as a field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace WP.V5.Spectral.FunnelSmallSpectrumProof
open WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped ENNReal

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma exists_nonzero_mem (V : Submodule ℂ H) (hV : V≠⊥) : ∃ v : H,v∈V ∧ v≠0 := by
  by_contra hn
  apply hV
  apply le_antisymm
  · intro v hv
    have hz : v=0 := by
      by_contra hz
      exact hn ⟨v,hv,hz⟩
    simpa only [Submodule.mem_bot] using hz
  · exact bot_le

lemma exists_smul_eq_of_extendedDimension_le_one (V : Submodule ℂ H)
    (hdim : extendedDimension V≤1) (u : H) (hu : u∈V) (hne : u≠0)
    (v : H) (hv : v∈V) : ∃ a : ℂ,a•u=v := by
  by_contra hn
  have hi : LinearIndependent ℂ ![u,v] := (LinearIndependent.pair_iff' hne).mpr
    (by simpa only [not_exists] using hn)
  have htwo : (2:ℝ≥0∞)≤extendedDimension V := by
    unfold extendedDimension
    refine le_iSup_of_le 2 (le_iSup_of_le
      (show ∃ w : Fin 2→H,LinearIndependent ℂ w ∧ ∀ i,w i∈V from
        ⟨![u,v],hi,by intro i;fin_cases i;exact hu;exact hv⟩) ?_)
    norm_num
  have hbad := htwo.trans hdim
  norm_num at hbad

lemma mem_eigenspace_iff (A : H→ₗ.[ℂ]H) (lam : ℝ) (u : H) :
    u∈eigenspace A lam ↔ ∃ hu : u∈A.domain,A ⟨u,hu⟩=(lam:ℂ)•u := by
  change u∈(LinearMap.ker (A.toFun-(lam:ℂ)•A.domain.subtype)).map A.domain.subtype ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨v.property,?_⟩
    change A v-(lam:ℂ)•(v:H)=0 at hv
    exact sub_eq_zero.mp hv
  · rintro ⟨hu,h⟩
    refine ⟨⟨u,hu⟩,?_,rfl⟩
    change A ⟨u,hu⟩-(lam:ℂ)•u=0
    exact sub_eq_zero.mpr h

lemma eigenvalue_eq_of_common_nonzero (A : H→ₗ.[ℂ]H) (lam mu : ℝ) (u : H)
    (hl : u∈eigenspace A lam) (hm : u∈eigenspace A mu) (hne : u≠0) : lam=mu := by
  obtain ⟨hul,hAl⟩ := (mem_eigenspace_iff A lam u).mp hl
  obtain ⟨hum,hAm⟩ := (mem_eigenspace_iff A mu u).mp hm
  have he : (lam:ℂ)•u=(mu:ℂ)•u := hAl.symm.trans
    ((congrArg (fun v : A.domain=>A v) (show (⟨u,hul⟩:A.domain)=⟨u,hum⟩ from Subtype.ext rfl)).trans hAm)
  have hz : ((lam:ℂ)-(mu:ℂ))•u=0 := by rw [sub_smul,he,sub_self]
  rcases smul_eq_zero.mp hz with h|h
  · exact Complex.ofReal_injective (sub_eq_zero.mp h)
  · exact (hne h).elim

lemma subquarter_eigenvalue_unique (A : H→ₗ.[ℂ]H) (b : ℝ) (hb : b≤1/4)
    (hEig : IsEigenvalue A b)
    (hdim : extendedDimension (⨆ t : {r : ℝ // r≤1/4},eigenspace A t.val)≤1)
    (lam : ℝ) (hlam : lam≤1/4) (hlEig : IsEigenvalue A lam) : lam=b := by
  obtain ⟨u,hu,hune⟩ := exists_nonzero_mem (eigenspace A b) hEig
  obtain ⟨v,hv,hvne⟩ := exists_nonzero_mem (eigenspace A lam) hlEig
  obtain ⟨a,ha⟩ := exists_smul_eq_of_extendedDimension_le_one _ hdim u
    (eigenspace_le_subquarter_span A b hb hu) hune v
    (eigenspace_le_subquarter_span A lam hlam hv)
  have hvb : v∈eigenspace A b := by
    rw [←ha]
    exact (eigenspace A b).smul_mem a hu
  exact eigenvalue_eq_of_common_nonzero A lam b v hv hvb hvne

lemma extendedDimension_bot : extendedDimension (⊥ : Submodule ℂ H)=0 := by
  apply le_antisymm _ bot_le
  unfold extendedDimension
  refine iSup_le fun k=>iSup_le fun h=>?_
  obtain ⟨v,hi,hv⟩ := h
  have hk : k=0 := by
    by_contra hk
    let i : Fin k := ⟨0,Nat.pos_of_ne_zero hk⟩
    apply hi.ne_zero i
    simpa only [Submodule.mem_bot] using hv i
  subst k
  norm_num

lemma multiplicity_eq_zero_of_not_eigenvalue (A : H→ₗ.[ℂ]H) (lam : ℝ)
    (h : ¬IsEigenvalue A lam) : multiplicity A lam=0 := by
  have he : eigenspace A lam=⊥ := by
    by_contra hn
    exact h hn
  change extendedDimension (eigenspace A lam)=0
  rw [he,extendedDimension_bot]

end WP.V5.Spectral.FunnelSmallSpectrumProof
