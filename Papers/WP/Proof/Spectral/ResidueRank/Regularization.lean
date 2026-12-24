import Papers.WP.Proof.Spectral.ResidueRank.Schur
import Mathlib.Analysis.Meromorphic.Order

/-! The paper's own determinant pole-order argument, proved from an ordinary
simple matrix Laurent datum. The rank/pole estimate is NOT a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped BigOperators Topology
namespace WP.V5.Stage1.ResidueRank
open Matrix Filter

lemma determinant_analyticAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℂ→Matrix ι ι ℂ) (s0 : ℂ)
    (hF : ∀i j,AnalyticAt ℂ (fun s=>F s i j) s0) :
    AnalyticAt ℂ (fun s=>(F s).det) s0 := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro sigma _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _=>hF (sigma i) i))

/-- A factorization R=U*V yields an explicit analytic regularizer of
order r. No invertibility of the regular part or positive rank is needed. -/
lemma factored_determinant_regularizer (n r : ℕ)
    (F H : ℂ→Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin r) ℂ) (V : Matrix (Fin r) (Fin n) ℂ) (s0 : ℂ)
    (hH : ∀i j,AnalyticAt ℂ (fun s=>H s i j) s0)
    (hF : F=ᶠ[𝓝[≠] s0] (fun s=>H s+(s-s0)⁻¹ • (U*V))) :
    ∃g : ℂ→ℂ,AnalyticAt ℂ g s0 ∧
      (fun s=>(s-s0)^r*(F s).det)=ᶠ[𝓝[≠] s0] g := by
  let g : ℂ→ℂ:=fun s=>
    (Matrix.fromBlocks (H s) U (-V) ((s-s0) • (1 : Matrix (Fin r) (Fin r) ℂ))).det
  have hg : AnalyticAt ℂ g s0 := by
    apply determinant_analyticAt
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hH i j
      | inr j => exact analyticAt_const
    | inr i =>
      cases j with
      | inl j => exact analyticAt_const
      | inr j =>
        change AnalyticAt ℂ (fun s=>(s-s0)*(1 : Matrix (Fin r) (Fin r) ℂ) i j) s0
        fun_prop
  refine ⟨g,hg,?_⟩
  filter_upwards [hF,self_mem_nhdsWithin] with s hs hne
  rw [hs]
  exact (schur_residue_regularizer n r (H s) U V (s-s0) (sub_ne_zero.mpr hne)).symm

/-- Exact rank of the ACTUAL residue, derived by column-space factorization.
This is the full ordinary-matrix argument used in the source paragraph. -/
theorem rank_determinant_regularizer (n : ℕ) (F H : ℂ→Matrix (Fin n) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin n) ℂ) (s0 : ℂ)
    (hH : ∀i j,AnalyticAt ℂ (fun s=>H s i j) s0)
    (hF : F=ᶠ[𝓝[≠] s0] (fun s=>H s+(s-s0)⁻¹ • R)) :
    ∃g : ℂ→ℂ,AnalyticAt ℂ g s0 ∧
      (fun s=>(s-s0)^R.rank*(F s).det)=ᶠ[𝓝[≠] s0] g := by
  obtain ⟨U,V,hR⟩:=residue_rank_factorization n R
  apply factored_determinant_regularizer n R.rank F H U V s0 hH
  simpa only [←hR] using hF

lemma regularizer_order_bound (f : ℂ→ℂ) (s0 : ℂ) (r : ℕ)
    (h : ∃g : ℂ→ℂ,AnalyticAt ℂ g s0 ∧
      (fun s=>(s-s0)^r*f s)=ᶠ[𝓝[≠] s0] g) :
    MeromorphicAt f s0 ∧
      ((-(r : ℤ)) : WithTop ℤ)≤meromorphicOrderAt f s0 := by
  obtain ⟨g,hg,he⟩:=h
  have hp : MeromorphicAt (fun s : ℂ=>(s-s0)^(-(r : ℤ))) s0 := by fun_prop
  have hf : f=ᶠ[𝓝[≠] s0] (fun s=>(s-s0)^(-(r : ℤ))*g s) := by
    filter_upwards [he,self_mem_nhdsWithin] with s hs hne
    have hn : (s-s0)^r≠0 := pow_ne_zero r (sub_ne_zero.mpr hne)
    rw [zpow_neg,zpow_natCast,←hs,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  refine ⟨(hp.mul hg.meromorphicAt).congr hf.symm,?_⟩
  rw [meromorphicOrderAt_congr hf,fun_meromorphicOrderAt_mul hp hg.meromorphicAt,
    fun_meromorphicOrderAt_zpow_id_sub_const]
  exact le_add_of_nonneg_right hg.meromorphicOrderAt_nonneg

/-- In the actual meromorphic-order convention, the determinant pole order
is at most residue rank. Identically-zero determinants and rank0 are included. -/
theorem determinant_pole_order_le_rank (n : ℕ) (F H : ℂ→Matrix (Fin n) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin n) ℂ) (s0 : ℂ)
    (hH : ∀i j,AnalyticAt ℂ (fun s=>H s i j) s0)
    (hF : F=ᶠ[𝓝[≠] s0] (fun s=>H s+(s-s0)⁻¹ • R)) :
    MeromorphicAt (fun s=>(F s).det) s0 ∧
      ((-(R.rank : ℤ)) : WithTop ℤ)≤meromorphicOrderAt (fun s=>(F s).det) s0 :=
  regularizer_order_bound _ s0 R.rank (rank_determinant_regularizer n F H R s0 hH hF)

lemma determinant_pole_order_le_factor_dimension (n r : ℕ)
    (F H : ℂ→Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin r) ℂ) (V : Matrix (Fin r) (Fin n) ℂ) (s0 : ℂ)
    (hH : ∀i j,AnalyticAt ℂ (fun s=>H s i j) s0)
    (hF : F=ᶠ[𝓝[≠] s0] (fun s=>H s+(s-s0)⁻¹ • (U*V))) :
    MeromorphicAt (fun s=>(F s).det) s0 ∧
      ((-(r : ℤ)) : WithTop ℤ)≤meromorphicOrderAt (fun s=>(F s).det) s0 :=
  regularizer_order_bound _ s0 r (factored_determinant_regularizer n r F H U V s0 hH hF)

end WP.V5.Stage1.ResidueRank
