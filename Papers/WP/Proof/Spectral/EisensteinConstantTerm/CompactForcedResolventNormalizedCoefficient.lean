import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactForcedResolventCoefficient
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactForcedResolventContinuation
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OutgoingModeIndependence

/-! The actual continuum coefficient in the meromorphic compact-source
resolvent is uniquely fixed by the original zero-mean outgoing decomposition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators ComplexConjugate ENNReal

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.FermiCollar WP.V5.Spectral.FunnelModes
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- The exact original zero-mean outgoing decomposition must use the
normalized compact Eisenstein transform for every physical right parameter. -/
theorem original_compact_resolvent_normalized_outgoing_coefficient
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (g : Q → ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g)
    (s : ℂ) (hs : 1/2<s.re) (hIm : s.im≠0)
    {T₀ T Y : ℝ} (hY₀ : 0<T₀) (hT₀ : ∀ i, C.height i≤T₀) (hT : T₀<T)
    (hYT : T+1≤Y) (hY : 0<Y) (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (hOut : ∀ i : Fin C.count, ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      g (OrbitSurface.projection Γ (C.scaling i • logarithmicCuspPoint T₀ hY₀ (r,t)))=0)
    (hCut : ∀ i x, conj (originalIncomingCuspWave Γ C i (conj s) T x)*g x=0)
    (β : Fin C.count → ℂ) (w : V)
    (hZero : w ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (hRep : (w : Q→ℂ) =ᵐ[μ]
      ((partialResolvent (laplacian Γ hG) (s*(1-s)) (hg.2.toLp g) : Q→ℂ)-
        ∑ i,β i • originalIncomingCuspWave Γ C i (1-s) T)) :
    ∀ i : Fin C.count, (2*s-1)*β i=∫ p,conj (E i (conj s) p)*g p ∂μ := by
  classical
  let b (i : Fin C.count) := originalIncomingCuspWave Γ C i (1-s) T
  let U := partialResolvent (laplacian Γ hG) (s*(1-s)) (hg.2.toLp g)
  have hT' (i : Fin C.count) : C.height i<T := (hT₀ i).trans_lt hT
  have hLow (i : Fin C.count) : C.height i<Y := (hT' i).trans_le (by linarith)
  have hInj (i : Fin C.count) := original_atlas_strip_injOn Γ C i (hT₀ i)
  obtain ⟨u,B,hu,hU,_,hB⟩ := original_compact_forced_resolvent_has_outgoing_modes Γ C
    hG g hg s hs hIm T₀ hY₀ hOut hInj
  let α (i : Fin C.count) := B i/(T₀:ℂ)^(1-s)
  have hMean (i : Fin C.count) (y : ℝ) (hy : T₀<y) :
      (∫ t in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling i) t ⟨y,hY₀.trans hy⟩)) =
        α i*(y:ℂ)^(1-s) :=
    original_outgoing_horocycle_mean_of_log_mode Γ C u i s (B i) T₀ hY₀ (hB i) y hy
  have hMode (i : Fin C.count) (r : ℝ) (hr : 0<r) :
      actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r =
        α i*((Y:ℂ)^(1-s)*Complex.exp ((1-s)*(r:ℂ))) := by
    let y := Y*Real.exp r
    have hy : T₀<y := by
      have htY : T₀<Y := by linarith
      exact htY.trans_le (le_mul_of_one_le_right hY.le (Real.one_le_exp_iff.mpr hr.le))
    have hy₀ : 0<Y*Real.exp r := mul_pos hY (Real.exp_pos _)
    have hLog := original_horocycle_integral_eq_log_mode Γ C u i hY r
    rw [←hLog]
    simp only [Cusps.pullback,dite_eq_left hy₀,Cusps.horocycleMeasure]
    rw [hMean i (Y*Real.exp r) hy]
    have hExp : (Real.exp r : ℂ)^(1-s) = Complex.exp ((1-s)*(r : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ←Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,mul_comm]
    rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hY.le (Real.exp_pos _).le,hExp]
  have huC := continuous_of_zeroExtendedLift_continuousOn Γ hu.1.continuousOn
  have hSubα := original_right_outgoing_modes_subtracted_hasZeroTailMeans Γ C u huC s
    hY hLow hT' hYT α hMode
  have hOpp : (1-s).re<1/2 := by rw [Complex.sub_re,Complex.one_re]; linarith
  have hb (i : Fin C.count) : MemLp (b i) 2 μ :=
    original_outgoing_cusp_profile_memLp Γ C i (1-s) hOpp (hT' i)
  obtain ⟨ha,haLp⟩ := toLp_original_finite_mode_sum Γ C b hb α
  obtain ⟨hβ,hβLp⟩ := toLp_original_finite_mode_sum Γ C b hb β
  let a := u-∑ i,α i • b i
  let v := u-∑ i,β i • b i
  let hA : MemLp a 2 μ := hu.2.sub ha
  let hV : MemLp v 2 μ := hu.2.sub hβ
  let K := originalZeroMeanAtlasSubspace Γ C hArea Y hDeep
  have hDeep' : 1/(2*Real.sinh (1/4))<(Y⁻¹)⁻¹ := by simpa only [inv_inv] using hDeep
  have hAk : hA.toLp a∈K := by
    have h := (mem_original_zero_mean_atlas_subspace_iff Γ C hArea Y⁻¹ hDeep' a hA).mpr hSubα
    simpa only [K,inv_inv] using h
  have hVe : hV.toLp v=w := by
    apply Lp.ext
    refine hV.coeFn_toLp.trans ((hU.sub (Filter.EventuallyEq.refl _ _)).trans hRep.symm)
  have hVk : hV.toLp v∈K := hVe.symm ▸ hZero
  let δ (i : Fin C.count) := β i-α i
  let q := ∑ i,δ i • b i
  have hq : a-v=q := by
    dsimp only [a,v,q,δ]
    simp only [sub_smul,Finset.sum_sub_distrib]
    abel
  let hQ : MemLp q 2 μ := hq ▸ hA.sub hV
  have hQc : hQ.toLp q = hA.toLp a-hV.toLp v :=
    (MemLp.toLp_congr hQ (hA.sub hV) (Filter.EventuallyEq.of_eq hq.symm)).trans (MemLp.toLp_sub hA hV)
  have hQk : hQ.toLp q∈K := hQc.symm ▸ K.sub_mem hAk hVk
  have hQmeans := (mem_original_zero_mean_atlas_subspace_iff Γ C hArea Y⁻¹ hDeep' q hQ).mp
    (by simpa only [K,inv_inv] using hQk)
  have hδ : δ=0 := original_cutoff_mode_sum_coefficients_zero_of_zero_means Γ C (1-s) δ hT' hYT hY hQmeans
  intro i
  have hβα : β i=α i := sub_eq_zero.mp (congrFun hδ i)
  rw [hβα]
  exact (original_compact_resolvent_outgoing_coefficient_eq_eisenstein_pairing Γ C hG hArea
    E hE g hg.2 i s hs hIm (hT₀ i) hT (hCut i) u huC hU (α i) (hMean i)).symm

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
