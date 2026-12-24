import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.WeakCoordinateChangeTarget
import Papers.WP.Proof.Geometry.ActualFermiNeumann.WeakCoordinateChangeAnalysis
import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Weak gradients on the original coordinate plane transform under local C¹ diffeomorphisms. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set

open scoped ContDiff Convolution Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

/-- Real-kernel convolution on the original real-product coordinate plane. -/
private def smoothWeakFunction (f : Plane → ℂ) (k : Plane → ℝ) : Plane → ℂ :=
  f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip, volume] k

private theorem lsmul_kernel (f : Plane → ℂ) (k : Plane → ℝ) (x : Plane) :
    smoothWeakFunction f k x = ∫ p, k (x - p) • f p := by
  rw [smoothWeakFunction, convolution_def]
  rfl

/-- Compact smooth kernels smooth the original locally integrable function. -/
private theorem smoothWeakFunction_contDiff (f : Plane → ℂ) (hf : LocallyIntegrable f volume)
    (k : Plane → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothWeakFunction f k) :=
  hkc.contDiff_convolution_right _ hf hk

private theorem compact_kernel_weak_direction (f g : Plane → ℂ) (v : Plane)
    (hf : LocallyIntegrable f volume)
    (hWeak : ∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ p, f p * ((fderiv ℝ φ p v) : ℂ)) = -(∫ p, g p * (φ p : ℂ)))
    (k : Plane → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k) (x : Plane) :
    fderiv ℝ (smoothWeakFunction f k) x v = smoothWeakFunction g k x := by
  let L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip
  have : (volume : Measure Plane).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hk₁ : ContDiff ℝ 1 k := hk.of_le (by simp)
  change fderiv ℝ (f ⋆[L, volume] k) x v = _
  have hConv :
      HasFDerivAt (f ⋆[L, volume] k) ((f ⋆[L.precompR Plane, volume] fderiv ℝ k) x) x :=
    HasCompactSupport.hasFDerivAt_convolution_right L hkc hf hk₁ x
  rw [hConv.fderiv]
  rw [convolution_precompR_apply L hf (hkc.fderiv ℝ) (hk₁.continuous_fderiv one_ne_zero) x v]
  let φ : Plane → ℝ := fun p ↦ k (x - p)
  have hShift : ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane ↦ x - p) :=
    ContDiff.sub (f := fun _ : Plane ↦ x) (g := id) contDiff_const contDiff_id
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hk.comp hShift
  have hφc : HasCompactSupport φ := hkc.comp_homeomorph (Homeomorph.subLeft x)
  have hDeriv (p : Plane) : fderiv ℝ φ p v = -(fderiv ℝ k (x - p) v) := by
    have hsub : HasFDerivAt (fun z : Plane ↦ x - z) (-(ContinuousLinearMap.id ℝ Plane)) p := by
      exact (hasFDerivAt_id p).const_sub x
    have hcomp := ((hk₁.differentiable one_ne_zero (x - p)).hasFDerivAt.comp p hsub).fderiv
    change fderiv ℝ φ p = _ at hcomp
    rw [hcomp]
    simp
  have h := hWeak φ hφ hφc
  simp_rw [hDeriv, Complex.ofReal_neg, mul_neg, integral_neg] at h
  have he := neg_injective h
  change smoothWeakFunction f (fun p ↦ fderiv ℝ k p v) x = smoothWeakFunction g k x
  rw [lsmul_kernel, lsmul_kernel]
  simpa [φ, Complex.real_smul, mul_comm] using he

/-- Each original weak coordinate derivative commutes with compact smooth
convolution. The statement retains the literal two coordinate directions. -/
private theorem weak_gradient_convolution (f gx gy : Plane → ℂ)
    (h : WeakGradientOn univ f gx gy) (k : Plane → ℝ)
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k) :
    (∀ x, fderiv ℝ (smoothWeakFunction f k) x (1, 0) = smoothWeakFunction gx k x) ∧
    (∀ x, fderiv ℝ (smoothWeakFunction f k) x (0, 1) = smoothWeakFunction gy k x) := by
  have hf := locallyIntegrableOn_univ.mp h.1
  constructor
  · apply compact_kernel_weak_direction f gx (1, 0) hf _ k hk hkc
    intro φ hφ hφc
    simpa only [Measure.restrict_univ, testX] using (h.2.2.2 φ hφ hφc (subset_univ _)).1
  · apply compact_kernel_weak_direction f gy (0, 1) hf _ k hk hkc
    intro φ hφ hφc
    simpa only [Measure.restrict_univ, testY] using (h.2.2.2 φ hφ hφc (subset_univ _)).2

private theorem kernelSmooth_eq_weakFunction (k : Plane → ℝ) (f : Plane → ℂ) :
    kernelSmooth k f = smoothWeakFunction f k := by
  have : (volume : Measure Plane).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have : (volume : Measure Plane).IsNegInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  change k ⋆[scalarKernel, volume] f = f ⋆[scalarKernel.flip, volume] k
  rw [convolution_flip scalarKernel]

/-- Smooth the original weak gradient and both its coordinates with one
kernel. The approximating derivatives are the actual derivatives of F. -/
private theorem whole_plane_smooth_weak_approximation {f gx gy : Plane → ℂ}
    (h : WeakGradientOn univ f gx gy)
    (hf : Integrable f volume) (hx : Integrable gx volume) (hy : Integrable gy volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Plane → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ Integrable F volume ∧
      Integrable (fun x ↦ fderiv ℝ F x (1, 0)) volume ∧
      Integrable (fun x ↦ fderiv ℝ F x (0, 1)) volume ∧
      (∫ x, ‖f x - F x‖) < ε ∧
      (∫ x, ‖gx x - fderiv ℝ F x (1, 0)‖) < ε ∧
      (∫ x, ‖gy x - fderiv ℝ F x (0, 1)‖) < ε := by
  let family : Option Bool → Plane → ℂ
    | none => f
    | some false => gx
    | some true => gy
  have hFam : ∀ i, Integrable (family i) volume := by
    rintro (_ | (_ | _))
    · exact hf
    · exact hx
    · exact hy
  obtain ⟨k, hkd, hkc, hAppro⟩ := exists_smooth_kernel_approximation family hFam hε
  have : (volume : Measure Plane).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let F := kernelSmooth k f
  have hkI := hkd.continuous.integrable_of_hasCompactSupport (μ := volume) hkc
  have hI (w : Plane → ℂ) (hw : Integrable w volume) : Integrable (kernelSmooth k w) volume :=
    hkI.integrable_convolution scalarKernel hw
  have hd := weak_gradient_convolution f gx gy h k hkd hkc
  have hX : (fun x ↦ fderiv ℝ F x (1, 0)) = kernelSmooth k gx := by
    rw [show F = kernelSmooth k f from rfl, kernelSmooth_eq_weakFunction k f,
      kernelSmooth_eq_weakFunction k gx]
    exact funext hd.1
  have hY : (fun x ↦ fderiv ℝ F x (0, 1)) = kernelSmooth k gy := by
    rw [show F = kernelSmooth k f from rfl, kernelSmooth_eq_weakFunction k f,
      kernelSmooth_eq_weakFunction k gy]
    exact funext hd.2
  refine ⟨F, ?_, hI f hf, hX ▸ hI gx hx, hY ▸ hI gy hy, ?_, ?_, ?_⟩
  · rw [show F = kernelSmooth k f from rfl, kernelSmooth_eq_weakFunction k f]
    exact smoothWeakFunction_contDiff f hf.locallyIntegrable k hkd hkc
  · simpa only [family, F, norm_sub_rev] using hAppro none
  · change (∫ x, ‖gx x - (fun x ↦ fderiv ℝ F x (1, 0)) x‖) < ε
    rw [hX]
    simpa only [family, norm_sub_rev] using hAppro (some false)
  · change (∫ x, ‖gy x - (fun x ↦ fderiv ℝ F x (0, 1)) x‖) < ε
    rw [hY]
    simpa only [family, norm_sub_rev] using hAppro (some true)

private theorem cutoff_directional_formula {Ω : Set Plane}
    {f g : Plane → ℂ} (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqs : tsupport q ⊆ Ω) (v : Plane)
    (hfq : Integrable (fun p => f p * (q p : ℂ)) volume)
    (hgq : Integrable (fun p => g p * (q p : ℂ)) volume)
    (hfd : Integrable (fun p => f p * (fderiv ℝ q p v : ℂ)) volume)
    (hweak : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω →
      (∫ p, f p * (fderiv ℝ ψ p v : ℂ)) = -(∫ p, g p * (ψ p : ℂ)))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ p, (f p * (q p : ℂ)) * (fderiv ℝ φ p v : ℂ)) =
      -(∫ p, (g p * (q p : ℂ) + f p * (fderiv ℝ q p v : ℂ)) * (φ p : ℂ)) := by
  let ψ : Plane → ℝ := q * φ
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hq.mul hφ
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hψs : tsupport ψ ⊆ Ω := tsupport_mul_subset_left.trans hqs
  have hDφ : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ φ p v) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hI₁ := actual_test_mul_integrable isOpen_univ _ hDφ (hφc.fderiv_apply ℝ v)
    (subset_univ _) _ (hfq.locallyIntegrable.locallyIntegrableOn univ)
  have hI₂ := actual_test_mul_integrable isOpen_univ φ hφ hφc
    (subset_univ _) _ (hfd.locallyIntegrable.locallyIntegrableOn univ)
  have hI₃ := actual_test_mul_integrable isOpen_univ φ hφ hφc
    (subset_univ _) _ (hgq.locallyIntegrable.locallyIntegrableOn univ)
  have htest := hweak ψ hψ hψc hψs
  have htestL :
      (∫ p, f p * (fderiv ℝ ψ p v : ℂ)) =
        (∫ p, (f p * (q p : ℂ)) * (fderiv ℝ φ p v : ℂ)) +
          ∫ p, (f p * (fderiv ℝ q p v : ℂ)) * (φ p : ℂ) := by
    rw [← integral_add hI₁ hI₂]
    apply integral_congr_ae
    filter_upwards with p
    rw [show fderiv ℝ ψ p v = q p * fderiv ℝ φ p v + φ p * fderiv ℝ q p v by
      simp only [ψ, fderiv_mul (hq.differentiable (by simp) p)
        (hφ.differentiable (by simp) p), add_apply, smul_apply, smul_eq_mul]]
    push_cast
    ring
  have htestR : (∫ p, g p * (ψ p : ℂ)) = ∫ p, (g p * (q p : ℂ)) * (φ p : ℂ) := by
    apply integral_congr_ae
    filter_upwards with p
    simp only [ψ, Pi.mul_apply, Complex.ofReal_mul, mul_assoc]
  rw [htestL, htestR] at htest
  simp only [add_mul]
  rw [integral_add hI₃ hI₂]
  linear_combination htest

/-- The original weak gradient of a compact cutoff times a local function,
with all three resulting functions integrable on the whole plane. -/
private theorem integrable_weakGradient_cutoff {Ω : Set Plane} (hΩ : IsOpen Ω)
    {f gx gy : Plane → ℂ} (h : WeakGradientOn Ω f gx gy)
    (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqc : HasCompactSupport q) (hqs : tsupport q ⊆ Ω) :
    let F : Plane → ℂ := fun p => f p * (q p : ℂ)
    let X : Plane → ℂ := fun p => gx p * (q p : ℂ) + f p * (testX q p : ℂ)
    let Y : Plane → ℂ := fun p => gy p * (q p : ℂ) + f p * (testY q p : ℂ)
    WeakGradientOn univ F X Y ∧ Integrable F volume ∧ Integrable X volume ∧
      Integrable Y volume := by
  intro F X Y
  have hF : Integrable F volume := actual_test_mul_integrable hΩ q hq hqc hqs f h.1
  have hX := actual_test_mul_integrable hΩ q hq hqc hqs gx h.2.1
  have hY := actual_test_mul_integrable hΩ q hq hqc hqs gy h.2.2.1
  have hD (v : Plane) : Integrable (fun p => f p * (fderiv ℝ q p v : ℂ)) volume :=
    actual_test_mul_integrable hΩ _ ((hq.fderiv_right (by simp)).clm_apply contDiff_const)
      (hqc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hqs) f h.1
  have hXi : Integrable X volume := hX.add (hD (1, 0))
  have hYi : Integrable Y volume := hY.add (hD (0, 1))
  refine ⟨⟨hF.locallyIntegrable.locallyIntegrableOn univ,
    hXi.locallyIntegrable.locallyIntegrableOn univ,
    hYi.locallyIntegrable.locallyIntegrableOn univ, ?_⟩, hF, hXi, hYi⟩
  intro φ hφ hφc _
  simp only [Measure.restrict_univ]
  exact ⟨cutoff_directional_formula q hq hqs (1, 0) hF hX (hD (1, 0))
      (fun ψ hd hc hs => (weakGradientOn_full_formula h ψ hd hc hs).1) φ hφ hφc,
    cutoff_directional_formula q hq hqs (0, 1) hF hY (hD (0, 1))
      (fun ψ hd hc hs => (weakGradientOn_full_formula h ψ hd hc hs).2) φ hφ hφc⟩

/-- A local weak gradient agrees on every compact subdomain with an
integrable global weak gradient obtained by multiplication by a cutoff. -/
private theorem exists_compact_weakGradient_extension
    {U K : Set Plane} (hU : IsOpen U) (hK : K ⊆ U) (hKc : IsCompact K)
    {f gx gy : Plane → ℂ} (h : WeakGradientOn U f gx gy) :
    ∃ F X Y : Plane → ℂ, WeakGradientOn univ F X Y ∧
      Integrable F volume ∧ Integrable X volume ∧ Integrable Y volume ∧
      EqOn F f K ∧ EqOn X gx K ∧ EqOn Y gy K := by
  obtain ⟨P, hP, hKP, hPc⟩ := exists_isOpen_superset_and_isCompact_closure hKc
  obtain ⟨W, hW, hKW, hWP⟩ := hKc.exists_isOpen_closure_subset
    ((hU.inter hP).mem_nhdsSet.mpr fun x hx ↦ ⟨hK hx, hKP hx⟩)
  have hWc : IsCompact (closure W) :=
    hPc.of_isClosed_subset isClosed_closure
      (hWP.trans (inter_subset_right.trans subset_closure))
  obtain ⟨V, hV, hKV, hVW⟩ := hKc.exists_isOpen_closure_subset
    (hW.mem_nhdsSet.mpr hKW)
  obtain ⟨q, hqd, _, hqs, hqone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hW (isClosed_closure (s := V)) hVW
  have hqcl : tsupport q = closure W := by rw [tsupport, hqs]
  have hqU : tsupport q ⊆ U := hqcl ▸ hWP.trans inter_subset_left
  have hTest (p : Plane) (hp : p ∈ K) : q p = 1 ∧ fderiv ℝ q p = 0 := by
    have hNV : ∀ᶠ y in 𝓝 p, y ∈ V := hV.mem_nhds (hKV hp)
    have hE : q =ᶠ[𝓝 p] (fun _ : Plane ↦ (1 : ℝ)) :=
      hNV.mono fun y hy ↦ (hqone y).mp (subset_closure hy)
    exact ⟨hE.eq_of_nhds, hE.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))⟩
  let F : Plane → ℂ := fun p ↦ f p * (q p : ℂ)
  let X : Plane → ℂ := fun p ↦ gx p * (q p : ℂ) + f p * (testX q p : ℂ)
  let Y : Plane → ℂ := fun p ↦ gy p * (q p : ℂ) + f p * (testY q p : ℂ)
  have hqc : HasCompactSupport q := by
    change IsCompact (tsupport q)
    rw [hqcl]
    exact hWc
  obtain ⟨hF, hFi, hXi, hYi⟩ := integrable_weakGradient_cutoff hU h q hqd hqc hqU
  refine ⟨F, X, Y, hF, hFi, hXi, hYi, ?_, ?_, ?_⟩
  · intro p hp
    simp [F, (hTest p hp).1]
  · intro p hp
    simp [X, testX, (hTest p hp).1, (hTest p hp).2]
  · intro p hp
    simp [Y, testY, (hTest p hp).1, (hTest p hp).2]

private def pushedDirection (e : OpenPartialHomeomorph Plane Plane)
    (gx gy : Plane → ℂ) (v : Plane) (y : Plane) : ℂ :=
  (fderiv ℝ e.symm y v).1 • gx (e.symm y) +
    (fderiv ℝ e.symm y v).2 • gy (e.symm y)

private theorem continuousOn_directionComponent (e : OpenPartialHomeomorph Plane Plane)
    (he : ContDiffOn ℝ 1 e.symm e.target) (v : Plane) :
    ContinuousOn (fun y ↦ fderiv ℝ e.symm y v) e.target :=
  (he.continuousOn_fderiv_of_isOpen e.open_target le_rfl).clm_apply continuousOn_const

private theorem pushedDirection_locallyIntegrableOn
    (e : OpenPartialHomeomorph Plane Plane)
    (he : ContDiffOn ℝ 1 e e.source) (he' : ContDiffOn ℝ 1 e.symm e.target)
    {gx gy : Plane → ℂ} (hx : LocallyIntegrableOn gx e.source volume)
    (hy : LocallyIntegrableOn gy e.source volume) (v : Plane) :
    LocallyIntegrableOn (pushedDirection e gx gy v) e.target volume := by
  refine (locallyIntegrableOn_iff e.open_target.isLocallyClosed).mpr fun K hK hKc ↦ ?_
  have hx' := (coordinate_locallyIntegrableOn_comp_symm e he hx).integrableOn_compact_subset hK hKc
  have hy' := (coordinate_locallyIntegrableOn_comp_symm e he hy).integrableOn_compact_subset hK hKc
  have hCoe := (continuousOn_directionComponent e he' v).mono hK
  exact (hx'.continuousOn_smul hCoe.fst hKc).add (hy'.continuousOn_smul hCoe.snd hKc)

private theorem fderiv_comp_symm_eq_pushedDirection
    (e : OpenPartialHomeomorph Plane Plane) (he : ContDiffOn ℝ 1 e.symm e.target)
    (F : Plane → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (v : Plane) :
    EqOn (fun y ↦ fderiv ℝ (F ∘ e.symm) y v)
      (pushedDirection e (fun x ↦ fderiv ℝ F x (1, 0)) (fun x ↦ fderiv ℝ F x (0, 1)) v)
      e.target := by
  intro y hy
  have hInv := (he.differentiableOn (by simp) y hy).differentiableAt (e.open_target.mem_nhds hy)
  have hdiff := hF.differentiable (by simp) (e.symm y)
  have hcomp := (hdiff.hasFDerivAt.comp y hInv.hasFDerivAt).fderiv
  change fderiv ℝ (F ∘ e.symm) y v = _
  rw [hcomp]
  change fderiv ℝ F (e.symm y) (fderiv ℝ e.symm y v) = _
  let w := fderiv ℝ e.symm y v
  have hw : w = w.1 • ((1, 0) : Plane) + w.2 • ((0, 1) : Plane) := by
    ext <;> simp
  change fderiv ℝ F (e.symm y) w =
    w.1 • fderiv ℝ F (e.symm y) (1, 0) + w.2 • fderiv ℝ F (e.symm y) (0, 1)
  rw [← map_smul, ← map_smul, ← map_add, ← hw]

private theorem restrict_real_test {K V : Set Plane} (a : Plane → ℝ)
    (ha : tsupport a ⊆ K) (hKV : K ⊆ V) (u : Plane → ℂ) :
    (∫ y in V, u y * (a y : ℂ)) = ∫ y in K, a y • u y := by
  rw [actual_test_mul_integral_full V a (ha.trans hKV) u,
    ← actual_test_mul_integral_full K a ha u]
  apply integral_congr_ae
  exact ae_of_all _ fun y ↦ by
    change u y * (a y : ℂ) = a y • u y
    rw [Complex.real_smul, mul_comm]

private theorem directional_weak_change
    (e : OpenPartialHomeomorph Plane Plane)
    (he : ContDiffOn ℝ 1 e e.source) (he' : ContDiffOn ℝ 1 e.symm e.target)
    {u gx gy : Plane → ℂ} (h : WeakGradientOn e.source u gx gy)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ e.target) (v : Plane) :
    (∫ y in e.target, (u ∘ e.symm) y * (fderiv ℝ φ y v : ℂ)) =
      -(∫ y in e.target, pushedDirection e gx gy v y * (φ y : ℂ)) := by
  let K := tsupport φ
  let S := e.symm '' K
  have hSc : IsCompact S := hφc.image_of_continuousOn (e.symm.continuousOn.mono hφs)
  have hS : S ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hφs hy)
  obtain ⟨U, X, Y, hW, hU, hX, hY, hEqU, hEqX, hEqY⟩ :=
    exists_compact_weakGradient_extension e.open_source hS hSc h
  let a : Plane → ℝ := fun y ↦ fderiv ℝ φ y v
  let b : Plane → ℝ := fun y ↦ φ y * (fderiv ℝ e.symm y v).1
  let c : Plane → ℝ := fun y ↦ φ y * (fderiv ℝ e.symm y v).2
  have ha : ContinuousOn a K :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hCoe := (continuousOn_directionComponent e he' v).mono hφs
  have hb : ContinuousOn b K := hφ.continuous.continuousOn.mul hCoe.fst
  have hc : ContinuousOn c K := hφ.continuous.continuousOn.mul hCoe.snd
  have has : tsupport a ⊆ K := tsupport_fderiv_apply_subset ℝ v
  let test (w : Plane → ℝ) (f : Plane → ℂ) := ∫ y in K, w y • f (e.symm y)
  have hTestInt (w : Plane → ℝ) (hw : ContinuousOn w K)
      (f : Plane → ℂ) (hf : Integrable f volume) :
      IntegrableOn (fun y ↦ w y • f (e.symm y)) K volume :=
    ((coordinate_locallyIntegrableOn_comp_symm e he
      (hf.locallyIntegrable.locallyIntegrableOn e.source)).integrableOn_compact_subset
      hφs hφc).continuousOn_smul hw hφc
  have hRhs (f g : Plane → ℂ) (hf : Integrable f volume) (hg : Integrable g volume) :
      (∫ y in e.target, pushedDirection e f g v y * (φ y : ℂ)) = test b f + test c g := by
    rw [restrict_real_test φ Subset.rfl hφs]
    unfold test
    rw [← integral_add (hTestInt b hb f hf) (hTestInt c hc g hg)]
    apply setIntegral_congr_fun hφc.measurableSet
    intro y _
    simp only [pushedDirection, b, c, smul_add, mul_smul]
  rw [restrict_real_test a has hφs]
  have htU : test a u = test a U := by
    apply setIntegral_congr_fun hφc.measurableSet
    intro y hy
    change a y • u (e.symm y) = a y • U (e.symm y)
    rw [hEqU (mem_image_of_mem _ hy)]
  have htXY : (∫ y in e.target, pushedDirection e gx gy v y * (φ y : ℂ)) =
      ∫ y in e.target, pushedDirection e X Y v y * (φ y : ℂ) := by
    rw [restrict_real_test φ Subset.rfl hφs, restrict_real_test φ Subset.rfl hφs]
    apply setIntegral_congr_fun hφc.measurableSet
    intro y hy
    have hs : e.symm y ∈ S := mem_image_of_mem _ hy
    simp only [pushedDirection, hEqX hs, hEqY hs]
  change test a u = _
  rw [htU, htXY, hRhs X Y hX hY]
  apply eq_neg_iff_add_eq_zero.mpr
  by_contra hn
  have hn' : 0 < ‖test a U + (test b X + test c Y)‖ := norm_pos_iff.mpr hn
  obtain ⟨A, hA, hBound1⟩ := coordinate_test_difference_bound e he hφs hφc a ha
  obtain ⟨B, hB, hBound2⟩ := coordinate_test_difference_bound e he hφs hφc b hb
  obtain ⟨C, hC, hBound3⟩ := coordinate_test_difference_bound e he hφs hφc c hc
  let ε := ‖test a U + (test b X + test c Y)‖ / (A + B + C + 1)
  have hden : 0 < A + B + C + 1 := by positivity
  have hε : 0 < ε := div_pos hn' hden
  obtain ⟨F, hFd, hFi, hFxi, hFyi, hFU, hFX, hFY⟩ :=
    whole_plane_smooth_weak_approximation hW hU hX hY hε
  let Fx : Plane → ℂ := fun x ↦ fderiv ℝ F x (1, 0)
  let Fy : Plane → ℂ := fun x ↦ fderiv ℝ F x (0, 1)
  have hPush : ContDiffOn ℝ 1 (F ∘ e.symm) e.target :=
    (hFd.of_le (by simp)).contDiffOn.comp he' (mapsTo_univ _ _)
  have hSmooth := open_C1_directional_weak_formula e.open_target
    (F ∘ e.symm) hPush φ hφ hφc hφs v
  have hDeriv := fderiv_comp_symm_eq_pushedDirection e he' F hFd v
  have hR :
      (∫ y in e.target, fderiv ℝ (F ∘ e.symm) y v * (φ y : ℂ)) =
      (∫ y in e.target, pushedDirection e Fx Fy v y * (φ y : ℂ)) := by
    apply setIntegral_congr_fun e.open_target.measurableSet
    intro y hy
    change fderiv ℝ (F ∘ e.symm) y v * (φ y : ℂ) =
      pushedDirection e Fx Fy v y * (φ y : ℂ)
    exact congrArg (fun z : ℂ ↦ z * (φ y : ℂ)) (hDeriv hy)
  rw [hR, hRhs Fx Fy hFxi hFyi, restrict_real_test a has hφs] at hSmooth
  change test a F = -(test b Fx + test c Fy) at hSmooth
  have hZero := eq_neg_iff_add_eq_zero.mp hSmooth
  have h1 : ‖test a U - test a F‖ ≤ A * ε :=
    (hBound1 U F hU hFi).trans (mul_le_mul_of_nonneg_left hFU.le hA.le)
  have h2 : ‖test b X - test b Fx‖ ≤ B * ε :=
    (hBound2 X Fx hX hFxi).trans (mul_le_mul_of_nonneg_left hFX.le hB.le)
  have h3 : ‖test c Y - test c Fy‖ ≤ C * ε :=
    (hBound3 Y Fy hY hFyi).trans (mul_le_mul_of_nonneg_left hFY.le hC.le)
  have hDifference : test a U + (test b X + test c Y) =
      (test a U - test a F) + ((test b X - test b Fx) + (test c Y - test c Fy)) := by
    calc
      _ = test a U + (test b X + test c Y) - (test a F + (test b Fx + test c Fy)) := by
        rw [hZero, sub_zero]
      _ = _ := by abel
  have hNorm :
      ‖test a U + (test b X + test c Y)‖ ≤ (A + B + C) * ε := by
    rw [hDifference]
    exact (norm_add_le _ _).trans <| (add_le_add h1 <|
      (norm_add_le _ _).trans (add_le_add h2 h3)).trans_eq (by ring)
  have hDenom : (A + B + C + 1) * ε = ‖test a U + (test b X + test c Y)‖ := by
    dsimp [ε]
    field_simp
  nlinarith only [hNorm, hDenom, hε]

/-- Covariance of the exact two weak coordinates under the original local
C1 change of coordinates. -/
theorem ApprovedClassical.weak_coordinate_change : WeakCoordinateChangeTarget := by
  intro U V hU hV F inverseF hF hInverse hMap hMapInv hLeft hRight u gx gy h
  let e : OpenPartialHomeomorph Plane Plane := {
    toFun := F
    invFun := inverseF
    source := U
    target := V
    map_source' := hMap
    map_target' := hMapInv
    left_inv' := hLeft
    right_inv' := hRight
    open_source := hU
    open_target := hV
    continuousOn_toFun := hF.continuousOn
    continuousOn_invFun := hInverse.continuousOn }
  have he : ContDiffOn ℝ 1 e e.source := hF
  have he' : ContDiffOn ℝ 1 e.symm e.target := hInverse
  refine ⟨coordinate_locallyIntegrableOn_comp_symm e he h.1,
    pushedDirection_locallyIntegrableOn e he he' h.2.1 h.2.2.1 (1, 0),
    pushedDirection_locallyIntegrableOn e he he' h.2.1 h.2.2.1 (0, 1), ?_⟩
  intro φ hφ hφc hφs
  exact ⟨directional_weak_change e he he' h φ hφ hφc hφs (1, 0),
    directional_weak_change e he he' h φ hφ hφc hφs (0, 1)⟩

/-- The same compact smooth kernel commutes with both original weak derivatives. -/
theorem kernelSmooth_weakGradient (f gx gy : Plane → ℂ)
    (h : WeakGradientOn univ f gx gy) (k : Plane → ℝ)
    (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k) :
    (∀ x, fderiv ℝ (kernelSmooth k f) x (1, 0) = kernelSmooth k gx x) ∧
    (∀ x, fderiv ℝ (kernelSmooth k f) x (0, 1) = kernelSmooth k gy x) := by
  simpa only [kernelSmooth_eq_weakFunction] using weak_gradient_convolution f gx gy h k hk hkc

/-- The original weak gradient of a compact smooth multiplier extends to the plane. -/
theorem weakGradientOn_smooth_compact_mul {Ω : Set Plane} (hΩ : IsOpen Ω)
    {f gx gy : Plane → ℂ} (h : WeakGradientOn Ω f gx gy)
    (q : Plane → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqc : HasCompactSupport q) (hqs : tsupport q ⊆ Ω) :
    WeakGradientOn univ (fun p ↦ f p * (q p : ℂ))
      (fun p ↦ gx p * (q p : ℂ) + f p * (testX q p : ℂ))
      (fun p ↦ gy p * (q p : ℂ) + f p * (testY q p : ℂ)) :=
  (integrable_weakGradient_cutoff hΩ h q hq hqc hqs).1

end WP.V5.Stage1.FermiCollar
