module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Approximate identities and compactly supported integral estimates for C¹ plane coordinates. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Function MeasureTheory Set

open scoped ContDiff Convolution Topology

namespace WP.V5.Stage1.FermiCollar

abbrev CoordinatePlane := ℝ × ℝ

private theorem continuous_compact_integral_sub_shift
    {g : CoordinatePlane → ℂ} (hgc : Continuous g) (hgk : HasCompactSupport g)
    (hgi : Integrable g volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : CoordinatePlane, ‖t‖ < δ →
      (∫ x, ‖g (x - t) - g x‖) < ε := by
  have : (volume : Measure CoordinatePlane).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨R, hR⟩ := hgk.isBounded.subset_closedBall (0 : CoordinatePlane)
  let K := Metric.closedBall (0 : CoordinatePlane) (R + 1)
  have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hKf : volume K < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  let m := (volume : Measure CoordinatePlane).real K
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let η := ε / (m + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hDist⟩ :=
    Metric.uniformContinuous_iff.mp (hgk.uniformContinuous_of_continuous hgc) η hη
  refine ⟨min 1 δ, lt_min one_pos hδ, fun t ht => ?_⟩
  have ht₁ := (lt_min_iff.mp ht).1
  have htδ := (lt_min_iff.mp ht).2
  have hPoint (x : CoordinatePlane) : ‖g (x - t) - g x‖ ≤ K.indicator (fun _ => η) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have hxt : dist (x - t) x < δ := by
        simpa [dist_eq_norm, sub_sub_cancel_left, norm_neg] using htδ
      simpa only [dist_eq_norm] using (hDist hxt).le
    · rw [indicator_of_notMem hx]
      have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx ((Metric.mem_closedBall.mp (hR h)).trans (le_add_of_nonneg_right zero_le_one))
      have hgt : g (x - t) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
        apply hx
        have hr := Metric.mem_closedBall.mp (hR h)
        simp only [dist_zero_right] at hr
        change dist x 0 ≤ R + 1
        rw [dist_zero_right]
        have hnorm := norm_add_le (x - t) t
        rw [sub_add_cancel] at hnorm
        linarith
      simp [hgx, hgt]
  calc
    _ ≤ ∫ x, K.indicator (fun _ => η) x :=
      integral_mono ((hgi.comp_sub_right t).sub hgi).norm
        ((integrableOn_const hKf.ne).integrable_indicator hKm) hPoint
    _ = m * η := by rw [integral_indicator_const _ hKm]; rfl
    _ < ε := by
      have hmul : (m + 1) * η = ε := by
        dsimp [η]
        field_simp
      nlinarith only [hmul, hη]

/-- Translations of the actual Lebesgue-integrable complex function converge
in the integral of the norm. -/
private theorem integral_norm_sub_shift_lt {f : CoordinatePlane → ℂ} (hf : Integrable f volume)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : CoordinatePlane, ‖t‖ < δ →
      (∫ x, ‖f (x - t) - f x‖) < ε := by
  have : (volume : Measure CoordinatePlane).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨g, hgk, hfgi, hgc, hgi⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 3 by linarith)
  obtain ⟨δ, hδ, hShift⟩ :=
    continuous_compact_integral_sub_shift hgc hgk hgi (show 0 < ε / 3 by linarith)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have h₁ : Integrable (fun x ↦ ‖f x - g x‖) volume := (hf.sub hgi).norm
  have h₂ : Integrable (fun x ↦ ‖g (x - t) - g x‖) volume :=
    ((hgi.comp_sub_right t).sub hgi).norm
  have h₃ : Integrable (fun x ↦ ‖f (x - t) - g (x - t)‖) volume := h₁.comp_sub_right t
  have hDiff (x : CoordinatePlane) :
      f (x - t) - f x = (f (x - t) - g (x - t)) +
        ((g (x - t) - g x) + (g x - f x)) := by abel
  calc
    _ ≤ ∫ x, ‖f (x - t) - g (x - t)‖ + (‖g (x - t) - g x‖ + ‖f x - g x‖) :=
      integral_mono ((hf.comp_sub_right t).sub hf).norm (h₃.add (h₂.add h₁)) fun x => by
        simp only [Pi.sub_apply]
        rw [hDiff x, norm_sub_rev (f x) (g x)]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ = (∫ x, ‖f x - g x‖) + ((∫ x, ‖g (x - t) - g x‖) + ∫ x, ‖f x - g x‖) := by
      have hAdd := integral_add h₃ (h₂.add h₁)
      simp only [Pi.add_apply] at hAdd
      rw [hAdd, integral_add h₂ h₁,
        integral_sub_right_eq_self (μ := volume) (fun x ↦ ‖f x - g x‖) t]
    _ < ε := by linarith only [hfgi, hShift t ht]

def scalarKernel : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ

/-- Compact smoothing with the original product Lebesgue measure. -/
def kernelSmooth (k : CoordinatePlane → ℝ) (f : CoordinatePlane → ℂ) : CoordinatePlane → ℂ :=
  k ⋆[scalarKernel, volume] f

private theorem integral_norm_kernelSmooth_sub_le
    {f : CoordinatePlane → ℂ} (hf : Integrable f volume)
    {k : CoordinatePlane → ℝ} (hki : Integrable k volume)
    (hk0 : ∀ x, 0 ≤ k x) (hMass : (∫ x, k x) = 1)
    {δ ε : ℝ} (hSupp : support k ⊆ Metric.ball 0 δ)
    (hShift : ∀ t : CoordinatePlane, ‖t‖ < δ → (∫ x, ‖f (x - t) - f x‖) ≤ ε) :
    (∫ x, ‖kernelSmooth k f x - f x‖) ≤ ε := by
  have : (volume : Measure CoordinatePlane).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let D (x t : CoordinatePlane) : ℂ := k t • (f (x - t) - f x)
  have hMain := hki.convolution_integrand scalarKernel hf
  have hFixed := (hki.smul_prod hf).swap
  have hD : Integrable (uncurry D) (volume.prod volume) := by
    convert hMain.sub hFixed using 1
    funext p
    simp only [D, uncurry, scalarKernel, ContinuousLinearMap.lsmul_apply, smul_sub,
      Pi.sub_apply, Function.comp_apply]
    rfl
  have hNorm :
      Integrable (fun p : CoordinatePlane × CoordinatePlane ↦ ‖D p.1 p.2‖) (volume.prod volume) :=
    hD.norm
  have hMoll := hki.integrable_convolution scalarKernel hf
  have hBound : ∀ᵐ x ∂volume, ‖kernelSmooth k f x - f x‖ ≤ ∫ t, ‖D x t‖ := by
    filter_upwards [hMain.prod_right_ae] with x hFirst
    have hFirst' : Integrable (fun t ↦ k t • f (x - t)) volume := by
      simpa only [scalarKernel, ContinuousLinearMap.lsmul_apply] using hFirst
    have hIntegral : (∫ t, D x t) = kernelSmooth k f x - f x := by
      have hSub := integral_sub hFirst' (hki.smul_const (f x))
      simp only [← smul_sub] at hSub
      rw [show (fun t ↦ D x t) = (fun t ↦ k t • (f (x - t) - f x)) from rfl,
        hSub, integral_smul_const, hMass, one_smul]
      rfl
    rw [← hIntegral]
    exact norm_integral_le_integral_norm _
  have hAverage : ∀ t, (∫ x, ‖D x t‖) ≤ k t * ε := by
    intro t
    simp_rw [D, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk0 t), integral_const_mul]
    by_cases ht : t ∈ support k
    · have ht' : ‖t‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hSupp ht
      exact mul_le_mul_of_nonneg_left (hShift t ht') (hk0 t)
    · simp [notMem_support.mp ht]
  have hDfun : Integrable (fun x ↦ ‖kernelSmooth k f x - f x‖) volume :=
    (hMoll.sub hf).norm
  calc
    _ ≤ ∫ x, ∫ t, ‖D x t‖ := integral_mono_ae hDfun hNorm.integral_prod_left hBound
    _ = ∫ t, ∫ x, ‖D x t‖ := integral_integral_swap hNorm
    _ ≤ ∫ t, k t * ε := integral_mono hNorm.swap.integral_prod_left
      (hki.mul_const ε) hAverage
    _ = ε := by rw [integral_mul_const, hMass, one_mul]

/-- One compact smooth probability kernel simultaneously approximates a finite
family of integrable functions in the integral of the norm. -/
theorem exists_smooth_kernel_approximation {ι : Type*} [Finite ι]
    (f : ι → CoordinatePlane → ℂ) (hf : ∀ i, Integrable (f i) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : CoordinatePlane → ℝ, ContDiff ℝ (⊤ : ℕ∞) k ∧ HasCompactSupport k ∧
      ∀ i, (∫ x, ‖kernelSmooth k (f i) x - f i x‖) < ε := by
  obtain ⟨r, hr, hShift⟩ : ∃ r : ℝ, 0 < r ∧
      ∀ i t, ‖t‖ < r → (∫ x, ‖f i (x - t) - f i x‖) ≤ ε / 2 := by
    classical
    choose δ hδ h using fun i ↦ integral_norm_sub_shift_lt (hf i) (half_pos hε)
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i ↦ hι.elim i⟩
    · let _ := Fintype.ofFinite ι
      let r := Finset.univ.inf' Finset.univ_nonempty δ
      refine ⟨r, (Finset.lt_inf'_iff Finset.univ_nonempty).2 (fun i _ ↦ hδ i), fun i t ht ↦ ?_⟩
      exact (h i t (ht.trans_le (Finset.inf'_le δ (Finset.mem_univ i)))).le
  let b : ContDiffBump (0 : CoordinatePlane) :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  let k := b.normed (volume : Measure CoordinatePlane)
  refine ⟨k, b.contDiff_normed, b.hasCompactSupport_normed, fun i ↦ ?_⟩
  have hki := b.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))
  have hs : support k ⊆ Metric.ball 0 r := by
    rw [show k = b.normed volume from rfl, b.support_normed_eq]
    exact Metric.ball_subset_ball (show r / 2 ≤ r by linarith)
  exact (integral_norm_kernelSmooth_sub_le (hf i)
    (hki.continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed)
    (b.nonneg_normed (μ := volume)) b.integral_normed hs (hShift i)).trans_lt (half_lt_self hε)

private theorem planeVolumeHaar : (volume : Measure CoordinatePlane).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private theorem coordinate_absJacobian_continuousOn
    (e : OpenPartialHomeomorph CoordinatePlane CoordinatePlane)
    (he : ContDiffOn ℝ 1 e e.source) :
    ContinuousOn (fun x ↦ |(fderiv ℝ e x).det|) e.source :=
  (ContinuousLinearMap.continuous_det.comp_continuousOn
    (he.continuousOn_fderiv_of_isOpen e.open_source le_rfl)).abs

private theorem coordinate_fderivWithin
    (e : OpenPartialHomeomorph CoordinatePlane CoordinatePlane)
    (he : ContDiffOn ℝ 1 e e.source) {S : Set CoordinatePlane} (hS : S ⊆ e.source) :
    ∀ x ∈ S, HasFDerivWithinAt e (fderiv ℝ e x) S x := by
  intro x hx
  exact (((he.differentiableOn (by simp) x (hS hx)).differentiableAt
    (e.open_source.mem_nhds (hS hx))).hasFDerivAt).hasFDerivWithinAt

/-- The actual inverse coordinate map preserves local integrability in the
two real coordinates, using the original product Lebesgue measure. -/
theorem coordinate_locallyIntegrableOn_comp_symm
    (e : OpenPartialHomeomorph CoordinatePlane CoordinatePlane)
    (he : ContDiffOn ℝ 1 e e.source) {u : CoordinatePlane → ℂ}
    (hu : LocallyIntegrableOn u e.source volume) :
    LocallyIntegrableOn (u ∘ e.symm) e.target volume := by
  have := planeVolumeHaar
  refine (locallyIntegrableOn_iff e.open_target.isLocallyClosed).mpr fun K hK hKc ↦ ?_
  let S := e.symm '' K
  have hS : S ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hK hy)
  have hSc : IsCompact S := hKc.image_of_continuousOn (e.symm.continuousOn.mono hK)
  have hImage : e '' S = K := e.toPartialEquiv.image_symm_image_of_subset_target hK
  rw [← hImage]
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hSc.measurableSet
    (coordinate_fderivWithin e he hS) (e.injOn.mono hS) _).mpr
  have hBase := hu.integrableOn_compact_subset hS hSc
  have hJac := (coordinate_absJacobian_continuousOn e he).mono hS
  apply (hBase.continuousOn_smul hJac hSc).congr_fun ?_ hSc.measurableSet
  intro x hx
  simp only [Function.comp_apply, e.left_inv (hS hx)]

/-- Compactly localized integral tests after the same change of variables
are bounded by the original local integral of the norm. -/
private theorem coordinate_test_integral_bound
    (e : OpenPartialHomeomorph CoordinatePlane CoordinatePlane)
    (he : ContDiffOn ℝ 1 e e.source) {K : Set CoordinatePlane}
    (hK : K ⊆ e.target) (hKc : IsCompact K)
    (a : CoordinatePlane → ℝ) (ha : ContinuousOn a K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinatePlane → ℂ,
      IntegrableOn u (e.symm '' K) volume →
      ‖∫ y in K, a y • u (e.symm y)‖ ≤ C * ∫ x in e.symm '' K, ‖u x‖ := by
  have := planeVolumeHaar
  let S := e.symm '' K
  have hS : S ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hK hy)
  have hSc : IsCompact S := hKc.image_of_continuousOn (e.symm.continuousOn.mono hK)
  have hImage : e '' S = K := e.toPartialEquiv.image_symm_image_of_subset_target hK
  let w := fun x ↦ |(fderiv ℝ e x).det| * a (e x)
  have hw : ContinuousOn w S :=
    ((coordinate_absJacobian_continuousOn e he).mono hS).mul
      (ha.comp (e.continuousOn.mono hS) fun x hx ↦ hImage ▸ mem_image_of_mem _ hx)
  obtain ⟨B, hB⟩ := hSc.exists_bound_of_continuousOn hw
  let C := max 1 B
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun u hu ↦ ?_⟩
  have hCov := integral_image_eq_integral_abs_det_fderiv_smul volume hSc.measurableSet
      (coordinate_fderivWithin e he hS) (e.injOn.mono hS)
      (fun y ↦ a y • u (e.symm y))
  have hEq : (∫ y in K, a y • u (e.symm y)) = ∫ x in S, w x • u x := by
    rw [← hImage, hCov]
    apply setIntegral_congr_fun hSc.measurableSet
    intro x hx
    simp only [w, e.left_inv (hS hx), mul_smul]
  rw [hEq]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hu.continuousOn_smul hw hSc).norm
    (hu.norm.const_mul C) hSc.measurableSet fun x hx ↦ ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((hB x hx).trans (le_max_right _ _)) (norm_nonneg _)

/-- An integral test depends continuously on its source function in L¹
through the original coordinate map. -/
theorem coordinate_test_difference_bound
    (e : OpenPartialHomeomorph CoordinatePlane CoordinatePlane)
    (he : ContDiffOn ℝ 1 e e.source) {K : Set CoordinatePlane}
    (hK : K ⊆ e.target) (hKc : IsCompact K)
    (a : CoordinatePlane → ℝ) (ha : ContinuousOn a K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : CoordinatePlane → ℂ,
      Integrable u volume → Integrable v volume →
      ‖(∫ y in K, a y • u (e.symm y)) - (∫ y in K, a y • v (e.symm y))‖ ≤
        C * ∫ x, ‖u x - v x‖ := by
  obtain ⟨C, hC, hBound⟩ := coordinate_test_integral_bound e he hK hKc a ha
  refine ⟨C, hC, fun u v hu hv ↦ ?_⟩
  have hintegrable (w : CoordinatePlane → ℂ) (hw : Integrable w volume) :
      IntegrableOn (fun y ↦ a y • w (e.symm y)) K volume := by
    have hLoc := coordinate_locallyIntegrableOn_comp_symm e he
      (hw.locallyIntegrable.locallyIntegrableOn e.source)
    exact (hLoc.integrableOn_compact_subset hK hKc).continuousOn_smul ha hKc
  rw [← integral_sub (hintegrable u hu) (hintegrable v hv)]
  have h := hBound (u - v) (hu.sub hv).integrableOn
  simp only [Pi.sub_apply, smul_sub] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact setIntegral_le_integral (hu.sub hv).norm (ae_of_all _ fun _ ↦ norm_nonneg _)

end WP.V5.Stage1.FermiCollar
