import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalMovingEndBandTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMovingBandSpectralMiddle
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualSeparatedEndPoleMatching
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPhysicalEndWindowTrace

/-! The genuine moving crossed bands, original operator factorization,
and compact-cell signed trace determine each exact original end readout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Spectral.ModelZeta
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Stage1.GoodPantsLowerCount

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

private abbrev SpectralPoint := RightSpectralParameter

private def initialPoint (r : ℝ) (hr : 1 < r) : SpectralPoint :=
  ⟨(r : ℂ),by change (1 / 2 : ℝ) < (r : ℂ).re; rw [Complex.ofReal_re]; linarith⟩

private theorem nonreal_band_spectral_image_ne_energy (z : SpectralPoint)
    (hz : z.val.im ≠ 0) (s : ℝ≥0) : z.val * (1 - z.val) ≠ (modelEnergy s.val : ℂ) := by
  intro h
  have hIm := congrArg Complex.im h
  have hRe : (1 / 2 : ℝ) < z.val.re := z.property
  simp only [Complex.mul_im,Complex.sub_im,Complex.sub_re,Complex.one_im,
    Complex.one_re,Complex.ofReal_im] at hIm
  exact mul_ne_zero hz (show 1 - 2 * z.val.re ≠ 0 by linarith) (by linear_combination hIm)

private theorem initial_band_spectral_image_ne_energy (r : ℝ) (hr : 1 < r) (s : ℝ≥0) :
    (r : ℂ) * (1 - (r : ℂ)) ≠ (modelEnergy s.val : ℂ) := by
  intro h
  have hRe := congrArg Complex.re h
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.ofReal_re] at hRe
  have hNonneg : 0 ≤ modelEnergy s.val := by
    rcases lt_or_eq_of_le s.property with hs | hs
    · exact (modelEnergy_positive _ hs).le
    · rw [← hs,modelEnergy_at_zero]
  have hNeg : r * (1 - r) < 0 := mul_neg_of_pos_of_neg (zero_lt_one.trans hr) (sub_neg.mpr hr)
  exact hNeg.not_ge (hRe ▸ hNonneg)

/-- The signed integral from the same original squared partition and
complete model compensation, over the original fundamental domain. -/
def actualWindowEndInitialIntegrand (s : ℝ≥0) (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ActualCompleteGreenWindowSlice s A B e m A₁ B₁ A₂ B₂)
    (j : Fin 3) (r w : ℝ) (x : ℍ) : ℂ :=
  (((P.ends j (OrbitSurface.projection (sourceGroup s) x)) ^ 2 : ℝ) : ℂ) *
    actualGreenInitialRelativeDiagonal s r w x -
      actualPositiveGreenMarkedDiagonal s P.markedRegion P.ends r w j x

/-- The exact original observed/relative operator, using the same
reduced-space comparison model and original actual resolvent. -/
def actualEndPhysicalRelativeOperator {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : ℝ≥0) (O : normalSourceHilbert literalNormalSourceFamily s →L[ℂ] H)
    (C : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  O.comp ((partialResolvent (normalSourceOperator literalNormalSourceFamily s)
    (z * (1 - z))).comp O.adjoint) - C

/-- Analytic original reduced and residue coefficients with their
literal observed mode mass and initial original integral. -/
def ActualOriginalEndAnalyticReadout
    (S : Set ℝ≥0) (w : ℝ) (A B e m A₁ B₁ A₂ B₂ : ℝ) (j : Fin 3)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s) : Prop :=
    ∃ a b' : S → ℂ → ℂ,
      (∀ s, AnalyticOnNhd ℂ (a s) (rightHalfPlane (1 / 2))) ∧
      (∀ s, AnalyticOnNhd ℂ (b' s) (rightHalfPlane (1 / 2))) ∧
      ContinuousOn (fun p : S × ℂ => a p.1 p.2) {p | (1 / 2 : ℝ) < p.2.re} ∧
      ContinuousOn (fun p : S × ℂ => b' p.1 p.2) {p | (1 / 2 : ℝ) < p.2.re} ∧
      (∀ s : S, b' s (actualNormalPoleParameter s.val).val =
        (actualGreenObservedModeMass s.val ((P s).ends j) (u s.val) : ℂ)) ∧
      ∀ (s : S) (r : ℝ), 1 < r →
        let G := actualWindowEndInitialIntegrand s.val A B e m A₁ B₁ A₂ B₂ (P s) j r w
        let D := OrbitSurface.fundamentalDomain (sourceGroup s.val)
        IntegrableOn G D ∧ (∫ x in D,G x) =
          (a s (r : ℂ) + actualGreenInitialPoleValue s.val r * b' s (r : ℂ)) -
          (a s (w : ℂ) + actualGreenInitialPoleValue s.val w * b' s (w : ℂ))

set_option maxHeartbeats 2400000 in
-- The actual resolvent, localized pole, and crossed contraction use the same Hilbert operators.
/-- Each real original signed trace and the same observed mode identify
the jointly continuous analytic reduced and residue band readouts. -/
theorem exists_actual_original_analytic_end_band_readout
    {H E I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : Set ℝ≥0) (hS : IsCompact S) (w : ℝ) (hw : 1 < w)
    (A B e m A₁ B₁ A₂ B₂ : ℝ) (j : Fin 3)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s)
    (hu : ∀ s ∈ S, ‖u s‖ = 1)
    (huP : ∀ s ∈ S, normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ (u s) (u s))
    (b : HilbertBasis I ℂ H) (K L : S → ℂ → E →L[ℂ] H)
    (hK : ∀ s, AnalyticOnNhd ℂ (K s) (rightHalfPlane (1 / 2)))
    (hL : ∀ s, AnalyticOnNhd ℂ (L s) (rightHalfPlane (1 / 2)))
    (k l : S × SpectralPoint → lp (fun _ : I => E) 2) (hk : Continuous k) (hl : Continuous l)
    (hkRead : ∀ p i, k p i = (K p.1 p.2.val).adjoint (b i))
    (hlRead : ∀ p i, l p i = (L p.1 (conj p.2.val)).adjoint (b i))
    (V : ∀ s : S, normalSourceHilbert literalNormalSourceFamily s.val →L[ℂ] E)
    (hV : ∀ s, ‖V s‖ ≤ 1) (hVIso : ∀ s, Isometry (V s).adjoint)
    (hPM : ∀ f g : E, Continuous (fun s : S => inner ℂ ((V s).adjoint f)
      (normalSourcePoleProjection literalNormalSourceFamily s.val ((V s).adjoint g))))
    (hQM : ∀ f g : E, Continuous (fun a : S × SpectralPoint => inner ℂ ((V a.1).adjoint f)
      (normalSourceReducedResolvent literalNormalSourceFamily a.1.val a.2.val
        ((V a.1).adjoint g))))
    (O : ∀ s : S, normalSourceHilbert literalNormalSourceFamily s.val →L[ℂ] H)
    (C : S → SpectralPoint → H →L[ℂ] H) (hC : ∀ s, Continuous (C s))
    (hOMass : ∀ s : S, ‖O s (u s.val)‖ ^ 2 = actualGreenObservedModeMass s.val ((P s).ends j) (u s.val))
    (hFactor : ∀ (s : S) (z : SpectralPoint), z.val * (1 - z.val) ≠ (modelEnergy s.val.val : ℂ) →
      let R := partialResolvent (normalSourceOperator literalNormalSourceFamily s.val)
        (z.val * (1 - z.val))
      actualEndPhysicalRelativeOperator s.val (O s) (C s z) z.val =
        (K s z.val).comp (((V s).comp (R.comp (V s).adjoint)).comp (L s (conj z.val)).adjoint))
    (hRead : ∀ (s : S) (r : ℝ) (hr : 1 < r),
      let G := actualWindowEndInitialIntegrand s.val A B e m A₁ B₁ A₂ B₂ (P s) j r w
      let D := OrbitSurface.fundamentalDomain (sourceGroup s.val)
      let Tr := actualEndPhysicalRelativeOperator s.val (O s) (C s (initialPoint r hr)) (r : ℂ)
      let Tw := actualEndPhysicalRelativeOperator s.val (O s) (C s (initialPoint w hw)) (w : ℂ)
      IntegrableOn G D ∧ HasSum (fun i => inner ℂ (b i) ((Tr - Tw) (b i))) (∫ x in D,G x)) :
    ActualOriginalEndAnalyticReadout S w A B e m A₁ B₁ A₂ B₂ j P u := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let F := literalNormalSourceFamily
  let M (s : S) (z : ℂ) := (V s).comp ((normalSourceReducedResolvent F s.val z).comp (V s).adjoint)
  let N (s : S) (_ : ℂ) := (V s).comp ((normalSourcePoleProjection F s.val).comp (V s).adjoint)
  obtain ⟨hMA,hNA,hMW,hNW,hMB,hNB⟩ := actual_moving_band_spectral_middle
    Subtype.val continuous_subtype_val V hV hVIso (fun s => u s.val)
    (fun s => hu s.val s.property) (fun s => huP s.val s.property) hPM hQM
  obtain ⟨a,b',ha,hb,haC,hbC,hT⟩ := exists_physical_moving_end_band_readouts b K L hK hL
    k l hk hl hkRead hlRead M N hMA hNA hMW hNW hMB hNB
  refine ⟨a,b',ha,hb,haC.mono (fun _ h => ⟨mem_univ _,h⟩),
    hbC.mono (fun _ h => ⟨mem_univ _,h⟩),?_,?_⟩
  · intro s
    let p := actualNormalPoleParameter s.val
    let K₀ (z : SpectralPoint) := (K s z.val).comp (V s)
    let L₀ (z : SpectralPoint) := (V s).adjoint.comp (L s (conj z.val)).adjoint
    have hKC : Continuous K₀ := (hK s).continuousOn.domRestrict.clm_comp continuous_const
    have hConj : MapsTo conj (rightHalfPlane (1 / 2)) (rightHalfPlane (1 / 2)) := by
      intro z hz
      change (1 / 2 : ℝ) < (conj z).re
      rwa [Complex.conj_re]
    have hLA := analyticOnNhd_conjugated_adjoint (rightHalfPlane (1 / 2))
      (isOpen_lt continuous_const Complex.continuous_re) hConj (L s) (hL s)
    have hLC : Continuous L₀ := continuous_const.clm_comp hLA.continuousOn.domRestrict
    have hEq := actual_separated_end_pole_operator_eq F s.val p
      (actual_normal_pole_parameter_value s.val) (O s) (O s).adjoint K₀ L₀ (C s)
      hKC hLC (hC s) (fun z hz => by
        simpa only [actualEndPhysicalRelativeOperator,K₀,L₀,comp_assoc] using
          hFactor s z (nonreal_band_spectral_image_ne_energy z hz s.val))
    have hLeft : (O s).comp ((normalSourcePoleProjection F s.val).comp (O s).adjoint) =
        rankOne ℂ (O s (u s.val)) (O s (u s.val)) := by
      rw [huP s.val s.property]
      apply ContinuousLinearMap.ext
      intro y
      simp only [comp_apply,rankOne_apply,map_smul,adjoint_inner_right]
    have hRank := (b.hasSum_inner_mul_inner (O s (u s.val)) (O s (u s.val)))
    have hTarget : HasSum (fun i => inner ℂ (b i)
        (K s p.val (N s p.val ((L s (conj p.val)).adjoint (b i)))))
        (inner ℂ (O s (u s.val)) (O s (u s.val))) := by
      refine hRank.congr_fun ?_
      intro i
      have h := congrArg (fun T : H →L[ℂ] H => inner ℂ (b i) (T (b i))) hEq
      rw [hLeft] at h
      simpa only [K₀,L₀,N,comp_apply,rankOne_apply,inner_smul_right] using h.symm
    have hNorm : inner ℂ (O s (u s.val)) (O s (u s.val)) = ((‖O s (u s.val)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
    exact ((hT s p).2.unique hTarget).trans
      (hNorm.trans (congrArg (fun x : ℝ => (x : ℂ)) (hOMass s)))
  · intro s r hr
    have hTerm (x : ℝ) (hx : 1 < x) :
        HasSum (fun i => inner ℂ (b i)
          (actualEndPhysicalRelativeOperator s.val (O s) (C s (initialPoint x hx)) (x : ℂ) (b i)))
          (a s (x : ℂ) + actualGreenInitialPoleValue s.val x * b' s (x : ℂ)) := by
      let z := initialPoint x hx
      have hNe := initial_band_spectral_image_ne_energy x hx s.val
      have hR := ((normalSourceReducedResolvent_spec F s.val).2.2.2.2 z.val z.property hNe).2
      have hOp := hFactor s z hNe
      rw [hR] at hOp
      have hSum := physical_end_band_full_diagonal_readout b (K s z.val) (L s (conj z.val))
        (M s z.val) (N s z.val) (actualGreenInitialPoleValue s.val x) _ _ (hT s z).1 (hT s z).2
      refine hSum.congr_fun ?_
      intro i
      change inner ℂ (b i) (actualEndPhysicalRelativeOperator s.val (O s) (C s z) z.val (b i)) = _
      rw [hOp]
      simp only [M,N,comp_apply,add_apply,smul_apply,map_add,map_smul,actualGreenInitialPoleValue]
      rw [show z.val = (x : ℂ) from rfl,add_comm]
    obtain ⟨hI,hEq⟩ := hRead s r hr
    refine ⟨hI,?_⟩
    have hSgn := (hTerm r hr).sub (hTerm w hw)
    exact hEq.unique (by simpa only [sub_apply,inner_sub_right] using hSgn)

/-- The three actual band readouts supply the original moving
regularized trace on the unchanged complete partition. -/
theorem actual_green_window_end_trace_of_analytic_band_readouts
    (S : Set ℝ≥0) (hS : IsCompact S) (w : ℝ) (hw : 1 < w)
    (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ∀ s : S, ActualCompleteGreenWindowSlice s.val A B e m A₁ B₁ A₂ B₂)
    (u : ∀ s : ℝ≥0, normalSourceHilbert literalNormalSourceFamily s)
    (hRead : ∀ j, ActualOriginalEndAnalyticReadout S w A B e m A₁ B₁ A₂ B₂ j P u) :
    ActualGreenWindowEndTrace S w A B e m A₁ B₁ A₂ B₂ P u := by
  choose a b ha hb haC hbC hMass hInit using hRead
  exact actual_green_window_end_trace_of_physical_readouts S hS w hw A B e m A₁ B₁ A₂ B₂ P u
    a b ha hb haC hbC hMass hInit

end WP.V5.Spectral.SchulzeExact
