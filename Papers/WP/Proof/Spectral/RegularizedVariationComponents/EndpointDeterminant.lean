import Papers.WP.Proof.External.ActualResidualScattering
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements
import Papers.WP.Proof.Spectral.ResidueRank.Regularization

/-! The original determinant at the actual constant-mode endpoint.
The bordered determinant gives its exact noncancellation condition. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
open scoped MatrixGroups UpperHalfPlane Topology ENNReal

namespace WP.V5.Stage1.RegularizedHeat.ResidualEndpoint

open Set Filter MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.ResidueRank

set_option maxHeartbeats 1000000 in
-- The meromorphic order comparison elaborates the new analytic regularizer at the same point.
private theorem analytic_regularizer_pole_iff {f g : ℂ → ℂ} (s : ℂ)
    (hg : AnalyticAt ℂ g s)
    (hfg : (fun z => (z - s) * f z) =ᶠ[𝓝[≠] s] g) :
    MeromorphicAt f s ∧ (meromorphicOrderAt f s < 0 ↔ g s ≠ 0) := by
  have hBound := regularizer_order_bound f s 1 ⟨g,hg,by simpa only [pow_one] using hfg⟩
  refine ⟨hBound.1,?_⟩
  have hInv : f =ᶠ[𝓝[≠] s] (fun z => (z-s)^(-1 : ℤ) • g z) := by
    filter_upwards [hfg,self_mem_nhdsWithin] with z hz hne
    rw [zpow_neg_one,smul_eq_mul,← hz,← mul_assoc,
      inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_mul]
  refine ⟨fun hp => ?_,fun h0 => ?_⟩
  · have hTop : meromorphicOrderAt f s ≠ ⊤ := ne_top_of_lt (hp.trans_le le_top)
    obtain ⟨m,hm⟩ := WithTop.ne_top_iff_exists.mp hTop
    have hm₁ : (-1 : ℤ) ≤ m := WithTop.coe_le_coe.mp (by rw [hm]; exact hBound.2)
    have hm₂ : m < 0 := WithTop.coe_lt_coe.mp (by rw [hm,WithTop.coe_zero]; exact hp)
    have hm₃ : m = -1 := by omega
    have hOrder : meromorphicOrderAt f s = ((-1 : ℤ) : WithTop ℤ) := hm.symm.trans (congrArg _ hm₃)
    obtain ⟨g',hg',hg'0,he⟩ := (meromorphicOrderAt_eq_int_iff hBound.1).mp hOrder
    have hEq : g =ᶠ[𝓝[≠] s] g' := by
      filter_upwards [hfg,he,self_mem_nhdsWithin] with z hz h'z hne
      rw [← hz,h'z,zpow_neg_one,smul_eq_mul,← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr hne),one_mul]
    have hG : Tendsto g (𝓝[≠] s) (𝓝 (g s)) :=
      hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hG' : Tendsto g (𝓝[≠] s) (𝓝 (g' s)) :=
      (hg'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq.symm
    exact (tendsto_nhds_unique hG hG') ▸ hg'0
  · have hOrder := (meromorphicOrderAt_eq_int_iff hBound.1).mpr ⟨g,hg,h0,hInv⟩
    rw [hOrder]
    change ((-1 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ)
    exact WithTop.coe_lt_coe.mpr (by norm_num)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

private theorem actual_inner_one_one [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] :
    inner ℂ (ActualOperator.oneL2 Γ) (ActualOperator.oneL2 Γ) =
      ((OrbitSurface.area Γ univ).toReal : ℂ) := by
  have hOne : ⇑(ActualOperator.oneL2 Γ) =ᵐ[ActualPDE.surfaceArea Γ] (fun _ => (1 : ℂ)) :=
    MemLp.coeFn_toLp (memLp_const _)
  have hEq : (fun x => inner ℂ (ActualOperator.oneL2 Γ x) (ActualOperator.oneL2 Γ x))
      =ᵐ[ActualPDE.surfaceArea Γ] (fun _ => (1 : ℂ)) := by
    filter_upwards [hOne] with x hx
    rw [hx,RCLike.inner_apply,map_one,mul_one]
  rw [L2.inner_def,integral_congr_ae hEq,integral_const]
  simp [Measure.real,ActualPDE.surfaceArea]

set_option maxHeartbeats 1000000 in
-- The matrix proof keeps the constant mode and the exact bordered residue.
/-- The physical zero eigenspace gives the exact rank-one Laurent factors.
The constant eigenfunction determines the singular direction data, and
the value of the analytic bordered determinant exactly detects cancellation. -/
theorem actual_zero_scattering_bordered_residue
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    ∃ (c : Fin C.count → ℂ)
      (H : ℂ → Matrix (Fin C.count) (Fin C.count) ℂ),
      (∀ a, ∀ᵐ x ∂ActualPDE.surfaceArea Γ,
        Tendsto (fun s : ℂ => (s-1)*E a s x) (𝓝[≠] (1 : ℂ)) (𝓝 (c a))) ∧
      (∀ a b, AnalyticAt ℂ (fun s => H s a b) (1 : ℂ)) ∧
      let U : Matrix (Fin C.count) (Fin 1) ℂ :=
        fun a _ => ((OrbitSurface.area Γ univ).toReal : ℂ)*c a
      let V : Matrix (Fin 1) (Fin C.count) ℂ := fun _ b => star (c b)
      let G : ℂ → ℂ := fun s => (Matrix.fromBlocks (H s) U (-V)
        ((s-1) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).det
      scatteringMatrix Γ C E =ᶠ[𝓝[≠] (1 : ℂ)] (fun s => H s + (s-1)⁻¹ • (U*V)) ∧
      AnalyticAt ℂ G (1 : ℂ) ∧
      Tendsto (fun s : ℂ => (s-1)*scatteringDeterminant Γ C E s) (𝓝[≠] (1 : ℂ)) (𝓝 (G 1)) ∧
      (meromorphicOrderAt (scatteringDeterminant Γ C E) (1 : ℂ) < 0 ↔ G 1 ≠ 0) := by
  obtain ⟨w,R,H,hw,hRes,hGram,hH,hLaurent⟩ :=
    Classical.actual_eisenstein_residue_gram Γ C E hG hE hf 1 (by norm_num) le_rfl
  let : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨lt_top_iff_ne_top.mpr hf⟩
  have hConst (a : Fin C.count) : w a ∈ ActualOperator.constants Γ := by
    rw [← ActualOperator.zero_eigenspace_eq_constants Γ hG]
    simpa only [sub_self,mul_zero] using hw a
  have hCoords (a : Fin C.count) : ∃ d : ℂ, w a = d • ActualOperator.oneL2 Γ := by
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp (hConst a)
    exact ⟨d,hd.symm⟩
  choose c hc using hCoords
  have hOne : ⇑(ActualOperator.oneL2 Γ) =ᵐ[ActualPDE.surfaceArea Γ] (fun _ => (1 : ℂ)) :=
    MemLp.coeFn_toLp (memLp_const _)
  have hResc (a : Fin C.count) : ∀ᵐ x ∂ActualPDE.surfaceArea Γ,
      Tendsto (fun s : ℂ => (s-1)*E a s x) (𝓝[≠] (1 : ℂ)) (𝓝 (c a)) := by
    have hW : ⇑(w a) =ᵐ[ActualPDE.surfaceArea Γ] (fun _ => c a) := by
      rw [hc a]
      filter_upwards [Lp.coeFn_smul (c a) (ActualOperator.oneL2 Γ),hOne] with x hx h
      rw [hx,Pi.smul_apply,h,smul_eq_mul,mul_one]
    filter_upwards [hRes a,hW] with x h hx
    simpa only [Complex.ofReal_one,hx] using h
  refine ⟨c,H,hResc,by simpa only [Complex.ofReal_one] using hH,?_⟩
  intro U V G
  have hR : R = U*V := by
    ext i j
    rw [hGram,hc i,hc j,inner_smul_left,inner_smul_right,actual_inner_one_one Γ,
      Matrix.mul_apply,Fin.sum_univ_one]
    change star (c j) * (c i * ((OrbitSurface.area Γ univ).toReal : ℂ)) =
      (((OrbitSurface.area Γ univ).toReal : ℂ)*c i)*star (c j)
    ring
  have hL : scatteringMatrix Γ C E =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun s => H s+(s-1)⁻¹ • (U*V)) := by
    simpa only [Complex.ofReal_one,hR] using hLaurent
  have hG' : AnalyticAt ℂ G (1 : ℂ) := by
    apply determinant_analyticAt
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change AnalyticAt ℂ (fun s => H s i j) (1 : ℂ)
        simpa only [Complex.ofReal_one] using hH i j
      | inr j => exact analyticAt_const
    | inr i =>
      cases j with
      | inl j => exact analyticAt_const
      | inr j =>
        change AnalyticAt ℂ (fun s : ℂ => (s-1)*(1 : Matrix (Fin 1) (Fin 1) ℂ) i j) (1 : ℂ)
        fun_prop
  have hEq : (fun s : ℂ => (s-1)*scatteringDeterminant Γ C E s) =ᶠ[𝓝[≠] (1 : ℂ)] G := by
    filter_upwards [hL,self_mem_nhdsWithin] with s hs hne
    unfold scatteringDeterminant
    rw [hs]
    simpa only [pow_one] using
      (schur_residue_regularizer C.count 1 (H s) U V (s-1) (sub_ne_zero.mpr hne)).symm
  exact ⟨hL,hG',(hG'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq.symm,
    (analytic_regularizer_pole_iff 1 hG' hEq).2⟩

end WP.V5.Stage1.RegularizedHeat.ResidualEndpoint
