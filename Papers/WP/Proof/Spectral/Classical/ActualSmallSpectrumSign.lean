import Papers.WP.Proof.Spectral.Classical.PositiveActualGround
import Papers.WP.Proof.Spectral.ActualConjugation.Spectrum
import Papers.WP.Proof.Spectral.CriticalMatching.PartialEigenspaceOrthogonality
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteEigenspaceDimension

/-! Real eigensections and the multiplicity of the original complex L² operator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal ComplexConjugate

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.ActualConjugation
open WP.V5.Spectral.FunnelSmallSpectrumProof
open WP.V5.Stage1.CriticalMatching

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

private theorem smooth_representative_continuous
    {u : ActualPDE.Surface Γ → ℂ} (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    Continuous u := by
  apply (OrbitSurface.continuous_iff Γ u).mpr
  have hc := hu.1.continuousOn.comp_continuous
    (f := fun z : ℍ => (z : ℂ)) UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  convert hc using 1
  funext z
  simp [ActualPDE.zeroExtendedLift, z.im_pos]

private theorem conjugate_fixed_representative
    {u : ActualPDE.Surface Γ → ℂ} (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hReal : actualConjugate Γ (hu.2.toLp u) = hu.2.toLp u) :
    ∀ p, (u p).im = 0 := by
  have hCont := smooth_representative_continuous Γ hu
  have hContConj : Continuous (fun p => conj (u p)) := Complex.continuous_conj.comp hCont
  have hPoint : (fun p => conj (u p)) = u := by
    apply Measure.eq_of_ae_eq (μ := ActualPDE.surfaceArea Γ) _ hContConj hCont
    have hCa := actualConjugate_coe Γ (hu.2.toLp u)
    rw [hReal] at hCa
    filter_upwards [hCa, hu.2.coeFn_toLp] with p hCp hp
    simpa only [hp, Complex.star_def] using hCp.symm
  intro p
  have him := congrArg Complex.im (congrFun hPoint p)
  change (conj (u p)).im = (u p).im at him
  rw [Complex.conj_im] at him
  linarith

private theorem representative_conjugate_fixed
    {u : ActualPDE.Surface Γ → ℂ} (hu : MemLp u 2 (ActualPDE.surfaceArea Γ))
    (hReal : ∀ p, (u p).im = 0) :
    actualConjugate Γ (hu.toLp u) = hu.toLp u := by
  apply Lp.ext
  filter_upwards [actualConjugate_coe Γ (hu.toLp u), hu.coeFn_toLp] with p hC hp
  rw [hC, hp, Complex.star_def]
  exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im, hReal, neg_zero])

private theorem actual_inner_representatives
    {u v : ActualPDE.Surface Γ → ℂ}
    (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (huReal : ∀ p, (u p).im = 0) (hvReal : ∀ p, (v p).im = 0) :
    Integrable (fun p => (u p).re * (v p).re) (ActualPDE.surfaceArea Γ) ∧
      inner ℂ (hu.toLp u) (hv.toLp v) =
        ((∫ p, (u p).re * (v p).re ∂ActualPDE.surfaceArea Γ : ℝ) : ℂ) := by
  let f : ActualPDE.Surface Γ → ℂ := fun p =>
    inner ℂ (hu.toLp u p) (hv.toLp v p)
  let g : ActualPDE.Surface Γ → ℝ := fun p => (u p).re * (v p).re
  have hf : Integrable f (ActualPDE.surfaceArea Γ) := L2.integrable_inner _ _
  have hfg : f =ᵐ[ActualPDE.surfaceArea Γ] fun p => (g p : ℂ) := by
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with p hup hvp
    change inner ℂ (hu.toLp u p) (hv.toLp v p) = (g p : ℂ)
    rw [hup, hvp, RCLike.inner_apply]
    apply Complex.ext <;>
      simp [g, Complex.mul_re, Complex.mul_im, huReal p, hvReal p, mul_comm]
  have hg : Integrable g (ActualPDE.surfaceArea Γ) := by
    apply (Complex.reCLM.integrable_comp hf).congr
    filter_upwards [hfg] with p hp
    change (f p).re = g p
    rw [hp, Complex.ofReal_re]
  refine ⟨hg, ?_⟩
  rw [MeasureTheory.L2.inner_def]
  exact (integral_congr_ae hfg).trans (Complex.ofRealCLM.integral_comp_comm hg)

private theorem actual_eigenfunction_changes_sign_of_orthogonal
    {u v : ActualPDE.Surface Γ → ℂ}
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (hv : ActualPDE.IsSmoothSquareIntegrable Γ v)
    (huReal : ∀ p, (u p).im = 0) (hvReal : ∀ p, (v p).im = 0)
    (huPos : ∀ p, 0 < (u p).re) (hvNe : hv.2.toLp v ≠ 0)
    (hOrtho : inner ℂ (hu.2.toLp u) (hv.2.toLp v) = 0) :
    (∃ p, 0 < (v p).re) ∧ (∃ p, (v p).re < 0) := by
  obtain ⟨hInt,hInner⟩ := actual_inner_representatives Γ hu.2 hv.2 huReal hvReal
  have hIntZero : (∫ p, (u p).re * (v p).re ∂ActualPDE.surfaceArea Γ) = 0 := by
    exact Complex.ofReal_injective (hInner.symm.trans hOrtho)
  have hCont : Continuous (fun p => (u p).re * (v p).re) :=
    (Complex.continuous_re.comp (smooth_representative_continuous Γ hu)).mul
      (Complex.continuous_re.comp (smooth_representative_continuous Γ hv))
  have hProductNonzero : ¬ (fun p => (u p).re * (v p).re) =ᵐ[ActualPDE.surfaceArea Γ] 0 := by
    intro hZero
    have hPoint := Measure.eq_of_ae_eq (μ := ActualPDE.surfaceArea Γ) hZero hCont continuous_const
    have hvZero : v = 0 := by
      funext p
      have hp := congrFun hPoint p
      change (u p).re * (v p).re = 0 at hp
      exact Complex.ext ((mul_eq_zero.mp hp).resolve_left (huPos p).ne') (hvReal p)
    subst v
    exact hvNe hv.2.toLp_zero
  constructor
  · by_contra! hNoPos
    have hNonneg : 0 ≤ᵐ[ActualPDE.surfaceArea Γ] fun p => -((u p).re * (v p).re) :=
      ae_of_all _ fun p => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (huPos p).le (hNoPos p))
    apply hProductNonzero
    have hNegZero :=
      (integral_eq_zero_iff_of_nonneg_ae hNonneg hInt.neg).mp
        (by rw [integral_neg, hIntZero, neg_zero])
    filter_upwards [hNegZero] with p hp
    exact neg_eq_zero.mp hp
  · by_contra! hNoNeg
    have hNonneg : 0 ≤ᵐ[ActualPDE.surfaceArea Γ] fun p => (u p).re * (v p).re :=
      ae_of_all _ fun p => mul_nonneg (huPos p).le (hNoNeg p)
    exact hProductNonzero ((integral_eq_zero_iff_of_nonneg_ae hNonneg hInt).mp hIntZero)

private theorem actual_inner_conjugate_fixed
    {u : ActualPDE.Surface Γ → ℂ} (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huReal : ∀ p, (u p).im = 0)
    {lam : ℝ} {v : ActualOperator.H Γ}
    (hv : v ∈ eigenspace (ActualOperator.laplacian Γ hG) lam)
    (hvReal : actualConjugate Γ v = v) :
    conj (inner ℂ (hu.2.toLp u) v) = inner ℂ (hu.2.toLp u) v := by
  change v ∈ (eigenspace (ActualOperator.laplacian Γ hG) lam : Set _) at hv
  rw [ActualOperator.eigenspace_carrier_eq_pde Γ hG] at hv
  obtain ⟨f,hf,rfl⟩ := hv
  have hfReal := conjugate_fixed_representative Γ hf.1 hvReal
  rw [(actual_inner_representatives Γ hu.2 hf.1.2 huReal hfReal).2, Complex.conj_ofReal]

/-- If the original small eigenspan has dimension greater than one, then one
of its actual real eigensections takes both positive and negative values. -/
theorem actual_small_spectrum_dimension_le_one_of_no_sign_change
    {μ : ℝ} {u : ActualPDE.Surface Γ → ℂ} (hu : ActualPDE.IsEigenSection Γ μ u)
    (huReal : ∀ p, (u p).im = 0) (huPos : ∀ p, 0 < (u p).re)
    (huNe : hu.1.2.toLp u ≠ 0)
    (hNoSignChange : ∀ (lam : ℝ), lam ≤ 1 / 4 →
      ∀ (v : ActualPDE.Surface Γ → ℂ), ActualPDE.IsEigenSection Γ lam v →
      (∀ p, (v p).im = 0) → ¬ ((∃ p, 0 < (v p).re) ∧ (∃ p, (v p).re < 0))) :
    extendedDimension (⨆ lam : {r : ℝ // r ≤ 1 / 4},
      eigenspace (ActualOperator.laplacian Γ hG) lam.val) ≤ 1 := by
  let A := ActualOperator.laplacian Γ hG
  let q := hu.1.2.toLp u
  let V := Submodule.span ℂ {q}
  let C := actualConjugate Γ
  have hq : q ∈ eigenspace A μ := by
    change q ∈ (eigenspace (ActualOperator.laplacian Γ hG) μ : Set _)
    rw [ActualOperator.eigenspace_carrier_eq_pde Γ hG]
    exact ⟨u, hu, rfl⟩
  have hqReal : C q = q := representative_conjugate_fixed Γ hu.1.2 huReal
  have hNoOrthogonal (lam : ℝ) (hLim : lam ≤ 1 / 4) {v : ActualOperator.H Γ}
      (hv : v ∈ eigenspace A lam) (hvReal : C v = v) (hOrth : inner ℂ q v = 0) :
      v = 0 := by
    by_contra hNe
    change v ∈ (eigenspace (ActualOperator.laplacian Γ hG) lam : Set _) at hv
    rw [ActualOperator.eigenspace_carrier_eq_pde Γ hG] at hv
    obtain ⟨f,hf,rfl⟩ := hv
    have hfReal := conjugate_fixed_representative Γ hf.1 hvReal
    exact hNoSignChange lam hLim f hf hfReal
      (actual_eigenfunction_changes_sign_of_orthogonal Γ hu.1 hf.1 huReal hfReal huPos hNe hOrth)
  have hRealMem (lam : ℝ) (hLim : lam ≤ 1 / 4) {v : ActualOperator.H Γ}
      (hv : v ∈ eigenspace A lam) (hvReal : C v = v) : v ∈ V := by
    by_cases hEq : μ = lam
    · subst lam
      let a := inner ℂ q v / ((‖q‖ ^ 2 : ℝ) : ℂ)
      have ha : conj a = a := by
        dsimp only [a]
        rw [map_div₀, actual_inner_conjugate_fixed Γ hG hu.1 huReal hv hvReal, Complex.conj_ofReal]
      let w := v - a • q
      have hw : w ∈ eigenspace A μ := (eigenspace A μ).sub_mem hv ((eigenspace A μ).smul_mem _ hq)
      have hwReal : C w = w := by
        dsimp only [w]
        rw [map_sub, hvReal, actualConjugate_complex_smul, hqReal, Complex.star_def, ha]
      have hwOrth : inner ℂ q w = 0 := by
        have hNorm : ((‖q‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (pow_ne_zero 2 (norm_ne_zero_iff.mpr huNe))
        dsimp only [w,a]
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
        change _ - (_ / ((‖q‖ ^ 2 : ℝ) : ℂ)) * ((‖q‖ : ℂ) ^ 2) = 0
        rw [← Complex.ofReal_pow, div_mul_cancel₀ _ hNorm, sub_self]
      have hvEq : v = a • q := sub_eq_zero.mp (hNoOrthogonal μ hLim hw hwReal hwOrth)
      rw [hvEq]
      exact V.smul_mem _ (Submodule.subset_span (Set.mem_singleton q))
    · have hOrth := partial_eigenspaces_orthogonal A
        (ActualOperator.actual_laplacian_formal_symmetry Γ hG) μ lam hEq
      have hvZero := hNoOrthogonal lam hLim hv hvReal
        (Submodule.isOrtho_iff_inner_eq.mp hOrth _ hq _ hv)
      rw [hvZero]
      exact V.zero_mem
  refine (extendedDimension_mono (W := V) (iSup_le ?_)).trans ?_
  · rintro ⟨lam,hLim⟩ v hv
    change v ∈ eigenspace A lam at hv
    let r := v + C v
    let t := Complex.I • (v - C v)
    have hCv : C v ∈ eigenspace A lam := actual_eigenspace_conjugate Γ hG lam v hv
    have hCInv : C (C v) = v := actualConjugate_involutive Γ v
    have hr : r ∈ eigenspace A lam := (eigenspace A lam).add_mem hv hCv
    have ht : t ∈ eigenspace A lam :=
      (eigenspace A lam).smul_mem _ ((eigenspace A lam).sub_mem hv hCv)
    have hrReal : C r = r := by
      dsimp only [r]
      rw [map_add, hCInv, add_comm]
    have htReal : C t = t := by
      dsimp only [t]
      rw [actualConjugate_complex_smul, map_sub, hCInv, Complex.star_def, Complex.conj_I,
        neg_smul, ← smul_neg, neg_sub]
    have hvSplit : v = (1 / 2 : ℂ) • r + (-Complex.I / 2 : ℂ) • t := by
      dsimp only [r,t]
      rw [smul_smul, show (-Complex.I / 2 : ℂ) * Complex.I = 1 / 2 by
        rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg]]
      module
    rw [hvSplit]
    exact V.add_mem (V.smul_mem _ (hRealMem lam hLim hr hrReal))
      (V.smul_mem _ (hRealMem lam hLim ht htReal))
  · rw [extendedDimension_eq_finrank]
    change (Module.finrank ℂ (ℂ ∙ q) : ℝ≥0∞) ≤ 1
    rw [finrank_span_singleton huNe, Nat.cast_one]

end WP.V5.Spectral.Classical
