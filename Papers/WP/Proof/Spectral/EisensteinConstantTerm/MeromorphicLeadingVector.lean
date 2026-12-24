import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompleteFormResidual
import Mathlib.Analysis.Meromorphic.NormalForm

/-! A vector-valued meromorphic germ has an analytic representative or a
nonzero leading coefficient detected by its common regularizing power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Finite meromorphic pairs share a common scalar regularizer. -/
theorem meromorphicAt_original_pair {u : ℂ → U} {v : ℂ → V} {s : ℂ}
    (hu : MeromorphicAt u s) (hv : MeromorphicAt v s) :
    MeromorphicAt (fun z => (u z,v z)) s := by
  have h₁ := meromorphicAt_linear_test (ContinuousLinearMap.inl ℂ U V) hu
  have h₂ := meromorphicAt_linear_test (ContinuousLinearMap.inr ℂ U V) hv
  simpa using h₁.fun_add h₂

/-- Finitely many meromorphic scalar columns form a meromorphic vector. -/
theorem meromorphicAt_original_finite_vector {n : ℕ} {a : ℂ → Fin n → ℂ} {s : ℂ}
    (ha : ∀ i, MeromorphicAt (fun z => a z i) s) : MeromorphicAt a s := by
  let e (i : Fin n) : ℂ →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun k => if k=i then ContinuousLinearMap.id ℂ ℂ else 0
  have hSum : a = fun z => ∑ i, e i (a z i) := by
    funext z k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp [e]
    · intro i _ hi
      simp [e,Ne.symm hi]
    · simp
  rw [hSum]
  exact MeromorphicAt.fun_sum fun i _ => meromorphicAt_linear_test (e i) (ha i)

/-- Either the germ extends analytically or one strictly positive scalar
power has a nonzero analytic leading value. -/
theorem meromorphicAt_original_analytic_or_leading {f : ℂ → U} {s : ℂ}
    (hf : MeromorphicAt f s) :
    (∃ g : ℂ → U, AnalyticAt ℂ g s ∧ f =ᶠ[𝓝[≠] s] g) ∨
      ∃ (n : ℕ) (g : ℂ → U), 0<n ∧ AnalyticAt ℂ g s ∧ g s≠0 ∧
        (fun z => (z-s)^n • f z)=ᶠ[𝓝[≠] s] g := by
  let f' := toMeromorphicNFAt f s
  have he : f =ᶠ[𝓝[≠] s] f' := hf.eq_nhdsNE_toMeromorphicNFAt
  rcases (meromorphicNFAt_toMeromorphicNFAt (f := f) (x := s)) with hZero | ⟨k,g,hg,hg0,hEq⟩
  · exact Or.inl ⟨0,analyticAt_const,he.trans (hZero.filter_mono nhdsWithin_le_nhds)⟩
  have hEq' := he.trans (hEq.filter_mono nhdsWithin_le_nhds)
  by_cases h : 0≤k
  · let n := k.toNat
    have hn : (n : ℤ)=k := Int.toNat_of_nonneg h
    left
    refine ⟨fun z => (z-s)^n • g z,((analyticAt_id.sub analyticAt_const).pow n).smul hg,?_⟩
    filter_upwards [hEq'] with z hz
    change f z = (z-s)^n • g z
    rwa [←hn,Pi.smul_apply',Pi.pow_apply,zpow_natCast] at hz
  · have hk : k<0 := lt_of_not_ge h
    let n := (-k).toNat
    have hn : (n : ℤ)=-k := Int.toNat_of_nonneg (by omega)
    have hnp : 0<n := by omega
    right
    refine ⟨n,g,hnp,hg,hg0,?_⟩
    filter_upwards [hEq',self_mem_nhdsWithin] with z hz hzs
    have hz' : z-s≠0 := sub_ne_zero.mpr hzs
    have hk' : k=-(n:ℤ) := by omega
    change (z-s)^n • f z = g z
    rw [hz,Pi.smul_apply',Pi.pow_apply,hk',zpow_neg,zpow_natCast,smul_smul,
      mul_inv_cancel₀ (pow_ne_zero n hz'),one_smul]

#print axioms meromorphicAt_original_pair
#print axioms meromorphicAt_original_finite_vector
#print axioms meromorphicAt_original_analytic_or_leading

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
