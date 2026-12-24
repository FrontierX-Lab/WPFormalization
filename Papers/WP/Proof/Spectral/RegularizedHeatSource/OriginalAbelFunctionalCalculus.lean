import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.DarbouxWeak
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalContinuity
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SpectralIntegration

/-! Compact smooth even Abel tests act by their live Fourier multiplier
in the continuous calculus of the original shifted hyperbolic Laplacian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Filter MeasureTheory Set
open scoped CStarAlgebra InnerProductSpace MatrixGroups NNReal Topology UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.DetectorProof
open WP.V5.Spectral.HuangContinuous WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral

namespace WP.V5.AmbientSpectral

/-- The original energy multiplier and its shifted inverse symbol agree
after the same continuous spectral cutoff. -/
theorem darboux_multiplier_mul_original_cutoff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (R : E →L[ℂ] E) (hR : IsSelfAdjoint R)
    {δ : ℝ} (hδ : 0 < δ) (m : ℝ → ℝ) (hm : Continuous m)
    (k : ℝ → ℝ) (hk : Continuous k) (hmk : ∀ x > 0, k x = m (x⁻¹-1)) :
    darbouxRealCfc m (continuousResolventCutoffGenerator R δ) * continuousResolventCutoff R δ =
      continuousResolventCutoff R δ * darbouxRealCfc k R := by
  rw [darbouxRealCfc, cfc_cutoffGenerator_mul_cutoff R hR hδ m hm]
  let w (x : ℝ) := 1-δ/max x δ
  have hw : Continuous w := continuous_const.sub
    (continuous_const.div (continuous_id.max continuous_const)
      (fun x => (hδ.trans_le (le_max_right x δ)).ne'))
  change cfc (fun x => m (x⁻¹-1) * w x) R = cfc w R * cfc k R
  rw [←cfc_mul w k R hw.continuousOn hk.continuousOn]
  apply cfc_congr
  intro x _
  by_cases hx : x≤δ
  · simp [w,max_eq_right hx,hδ.ne']
  · change m (x⁻¹-1)*w x=w x*k x
    rw [hmk x (hδ.trans (lt_of_not_ge hx)),mul_comm]

private theorem original_abel_volterra_congr_nonnegative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ r ≥ 0, f r = g r) : darbouxVolterraIntegral f t = darbouxVolterraIntegral g t := by
  change (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, (Real.sinh r / Real.sinh s) • f r) =
    ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, (Real.sinh r / Real.sinh s) • g r
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.1] at hr
  change (Real.sinh r / Real.sinh s) • f r = (Real.sinh r / Real.sinh s) • g r
  rw [h r hr.1]

section FunctionalCalculus

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))


local notation "H" => ActualPDE.L2Space Γ
local notation "L" => ActualOperator.laplacian Γ hG
local notation "Core" => ActualOperator.compactCoreGraph Γ

/-- A path obeying the original compact-core Volterra equation has the
actual bounded-generator equation after the same physical cutoff. -/
private theorem original_darboux_cutoff_core_path (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hRange : spectrum ℝ R ⊆ Icc 0 1)
    (hShift : ∀ y, ∃ hD : R y ∈ (L).domain, L ⟨R y,hD⟩ + R y = y)
    (hInv : ∀ v : (L).domain, R (L v + (v : H)) = v) (S : ℝ → H →L[ℂ] H)
    (hS : ∀ v : H, ContinuousOn (fun t => S t v) (Ici 0))
    (hGraph : ∀ t ≥ 0, ∀ p ∈ Core, (S t p.1, S t p.2) ∈ (L).graph)
    (hVolterra : ∀ p ∈ Core, ∀ t ≥ 0,
      S t p.1 = p.1 - darbouxVolterraIntegral (fun r => S r p.2) t)
    (p : H × H) (hp : p ∈ Core) {δ : ℝ} (hδ : δ ∈ Ioc 0 1) :
    let P := continuousResolventCutoff R δ
    let D := continuousResolventCutoffGenerator R δ
    let hD := (continuousResolventCutoffGenerator_nonneg R (fun _ hx => (hRange hx).2) hδ).1
    ∀ t ≥ 0, P (S t p.1) =
      darbouxCfcPath D hD (darbouxSpectrumProfile D actualDarbouxScalarContinuousProfile) (P p.1) t := by
  intro P D hD
  let Pℝ := P.restrictScalars ℝ
  have hLink (r : ℝ) (hr : 0 ≤ r) : P (S r p.2) = D (P (S r p.1)) := by
    obtain ⟨y, hy, hΔ⟩ := (LinearPMap.mem_graph_iff L).mp (hGraph r hr p hp)
    change (y : H) = S r p.1 at hy
    change L y = S r p.2 at hΔ
    have hEq := (continuousResolventCutoff_graph L R hR hShift hInv hδ.1).2 y
    simpa only [hy, hΔ] using hEq
  have hCut (t : ℝ) (ht : 0 ≤ t) :
      P (S t p.1) = P p.1 - darbouxVolterraIntegral (fun r => D (P (S r p.1))) t := by
    have h := congrArg Pℝ (hVolterra p hp t ht)
    rw [map_sub, darbouxVolterraIntegral_comp Pℝ (hS p.2) ht] at h
    have hEq := original_abel_volterra_congr_nonnegative ht hLink
    change P (S t p.1) = P p.1 - darbouxVolterraIntegral (fun r => P (S r p.2)) t at h
    exact h.trans (congrArg (fun a => P p.1 - a) hEq)
  let Φ := darbouxSpectrumProfile D actualDarbouxScalarContinuousProfile
  have hScalar (t : ℝ) (ht : 0≤t) (ell : spectrum ℝ D) :
      Φ t ell=1-darbouxVolterraIntegral (fun r => ell.val * Φ r ell) t :=
    actualDarbouxScalarProfile_volterra ell.val ht
  obtain ⟨hc,_,he⟩ :=
    darbouxCfcPath_solves D hD Φ Φ.continuous.continuousOn hScalar (P p.1)
  exact darbouxVolterra_eq_of_same_initial D (P p.1) (fun t => P (S t p.1))
    (darbouxCfcPath D hD Φ (P p.1)) (P.continuous.comp_continuousOn (hS p.1)) hc hCut he

private theorem original_weighted_path_continuous (S : ℝ → H →L[ℂ] H)
    (hS : ∀ v : H, ContinuousOn (fun t => S t v) (Ici 0))
    (hContract : ∀ t ≥ 0, ∀ v : H, ‖S t v‖ ≤ ‖v‖)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (fun v : H => ∫ t in (0 : ℝ)..T, w t • S t v) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.mono (fun _ ht => ht.1) : ContinuousOn w (Icc 0 T))
  have hM0 : 0 ≤ M := (norm_nonneg (w 0)).trans (hM 0 ⟨le_rfl, hT⟩)
  let C : ℝ≥0 := ⟨M * T, mul_nonneg hM0 hT⟩
  have hLip : LipschitzWith C (fun v : H => ∫ t in (0 : ℝ)..T, w t • S t v) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have hInt (x : H) : IntervalIntegrable (fun t => w t • S t x) volume 0 T :=
      (((hw.smul (hS x)).mono (fun _ ht => ht.1))).intervalIntegrable_of_Icc hT
    simp only [dist_eq_norm, ← intervalIntegral.integral_sub (hInt u) (hInt v), ← smul_sub, ← map_sub]
    have hBound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := T) (C := M * ‖u - v‖) (f := fun t => w t • S t (u - v)) (by
        intro t ht
        rw [uIoc_of_le hT] at ht
        rw [norm_smul]
        exact mul_le_mul (hM t ⟨ht.1.le, ht.2⟩) (hContract t ht.1.le (u - v))
          (norm_nonneg _) hM0)
    change ‖∫ t in (0 : ℝ)..T, w t • S t (u - v)‖ ≤ M * T * ‖u - v‖
    simpa only [sub_zero, abs_of_nonneg hT, mul_right_comm M] using hBound
  exact hLip.continuous

/-- The radial average on the actual differential core acts by the
corresponding scalar integral in the original shifted calculus. -/
theorem original_weighted_core_path_eq_shifted_cfc (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hRange : spectrum ℝ R ⊆ Icc 0 1)
    (hShift : ∀ y, ∃ hD : R y ∈ (L).domain, L ⟨R y,hD⟩ + R y = y)
    (hInv : ∀ v : (L).domain, R (L v + (v : H)) = v)
    (S : ℝ → H →L[ℂ] H)
    (hS : ∀ v : H, ContinuousOn (fun t => S t v) (Ici 0))
    (hContract : ∀ t ≥ 0, ∀ v : H, ‖S t v‖ ≤ ‖v‖)
    (hGraph : ∀ t ≥ 0, ∀ p ∈ Core, (S t p.1, S t p.2) ∈ (L).graph)
    (hVolterra : ∀ p ∈ Core, ∀ t ≥ 0,
      S t p.1 = p.1 - darbouxVolterraIntegral (fun r => S r p.2) t)
    {T : ℝ} (hT : 0 ≤ T) (w : ℝ → ℝ) (hw : ContinuousOn w (Ici 0))
    (m : ℝ → ℝ) (hm : Continuous m)
    (hMultiplier : ∀ ell : ℝ, (∫ t in (0 : ℝ)..T, w t * actualDarbouxScalarProfile (t,ell)) = m ell)
    (k : ℝ → ℝ) (hk : Continuous k) (hmk : ∀ x > 0, k x = m (x⁻¹-1)) :
    ∀ v : H, (∫ t in (0 : ℝ)..T, w t • S t v) = darbouxRealCfc k R v := by
  let A (v : H) := ∫ t in (0 : ℝ)..T, w t • S t v
  let B := darbouxRealCfc k R
  have hDense : DenseRange R := by
    apply (ActualOperator.compactCoreGraph_dense Γ).mono
    intro x hx
    obtain ⟨p,hp,hx⟩ := Submodule.mem_map.mp hx
    have hpG : p∈(L).graph := by
      rw [ActualOperator.laplacian_graph]
      exact (ActualOperator.compactCoreGraph Γ).le_topologicalClosure hp
    obtain ⟨z,hz,_⟩ := (LinearPMap.mem_graph_iff L).mp hpG
    exact ⟨L z+z,(hInv z).trans (hz.trans hx)⟩
  have hStrong (v : H) := continuousResolventCutoff_strong R hR
    (fun _ hx => (hRange hx).1) hDense v
  have hContinuous : Continuous A := original_weighted_path_continuous Γ S hS hContract hw hT
  have hCore (x : H × H) (hx : x ∈ Core) : A x.1 = B x.1 := by
    have hEvent : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        continuousResolventCutoff R δ (A x.1) = continuousResolventCutoff R δ (B x.1) := by
      have hPositive : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
      have hBelow₀ : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 := Iio_mem_nhds zero_lt_one
      have hBelow : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 := hBelow₀.filter_mono nhdsWithin_le_nhds
      filter_upwards [hPositive, hBelow] with δ hδ hδ₁
      let P := continuousResolventCutoff R δ
      let D := continuousResolventCutoffGenerator R δ
      let hD := (continuousResolventCutoffGenerator_nonneg R (fun _ hx => (hRange hx).2) ⟨hδ, hδ₁.le⟩).1
      let Φ := darbouxSpectrumProfile D actualDarbouxScalarContinuousProfile
      let q := darbouxCfcPath D hD Φ (P x.1)
      have hPath : ∀ t ≥ 0, P (S t x.1) = q t :=
        original_darboux_cutoff_core_path Γ hG R hR hRange hShift hInv S hS hGraph hVolterra x hx ⟨hδ, hδ₁.le⟩
      have hIntS : IntervalIntegrable (fun t => w t • S t x.1) volume 0 T :=
        ((hw.smul (hS x.1)).mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hT
      have hIntΦ : IntervalIntegrable (fun t => w t • Φ t) volume 0 T :=
        ((hw.smul Φ.continuous.continuousOn).mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hT
      obtain ⟨hCfc, hPoint⟩ := darbouxCfcPath_weighted_integral D hD Φ w (P x.1) hIntΦ
      have hBundled : (∫ t in (0 : ℝ)..T, w t • Φ t) =
          (⟨fun ell : spectrum ℝ D => m ell.val, hm.comp continuous_subtype_val⟩ : C(spectrum ℝ D, ℝ)) := by
        ext ell
        exact (hPoint ell).trans (hMultiplier ell.val)
      calc
        P (A x.1) = ∫ t in (0 : ℝ)..T, w t • q t := by
          change P.restrictScalars ℝ (∫ t in (0 : ℝ)..T, w t • S t x.1) = _
          rw [← (P.restrictScalars ℝ).intervalIntegral_comp_comm hIntS]
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hT] at ht
          change P.restrictScalars ℝ (w t • S t x.1) = w t • q t
          rw [map_smul]
          exact congrArg (w t • ·) (hPath t ht.1)
        _ = darbouxRealCfc m D (P x.1) := by
          rw [show (∫ t in (0 : ℝ)..T, w t • q t) = _ from hCfc, hBundled,
            darbouxRealCfc_eq_cfcHom m D hD hm] <;> rfl
        _ = P (B x.1) := congrArg (fun C : H →L[ℂ] H => C x.1)
          (darboux_multiplier_mul_original_cutoff R hR hδ m hm k hk hmk)
    exact tendsto_nhds_unique (hStrong (A x.1))
      ((hStrong (B x.1)).congr' (hEvent.mono (fun _ h => h.symm)))
  have hEq : A = (B : H → H) := by
    refine Continuous.ext_on (ActualOperator.compactCoreGraph_dense Γ) hContinuous B.continuous ?_
    intro v hv
    obtain ⟨x, hx, hr⟩ := Submodule.mem_map.mp hv
    change x.1 = v at hr
    rw [← hr]
    exact hCore x hx
  exact congrFun hEq

end FunctionalCalculus

section Original

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
  [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]

local notation "Q" => ActualPDE.Surface l.group
local notation "μ" => ActualPDE.surfaceArea l.group
local notation "H" => ActualPDE.L2Space l.group
local notation "S" => originalNativeSphericalAverage Γ l
local notation "L" => ActualOperator.laplacian l.group hG
local notation "Core" => ActualOperator.compactCoreGraph l.group

/-- The literal full Abel periodization of a compact smooth even test is
the operator in the actual shifted Laplacian calculus. -/
theorem original_abel_pairing_eq_shifted_cfc
    (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hRange : spectrum ℝ R ⊆ Icc 0 1)
    (hShift : ∀ y, ∃ hD : R y ∈ (L).domain, L ⟨R y,hD⟩ + R y = y)
    (hInv : ∀ v : (L).domain, R (L v + (v : H)) = v)
    (f : ℝ → ℝ) (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (hEven : Function.Even f) {T : ℝ} (hT : 0 ≤ T) (hf : ∀ t > T, f t = 0)
    (m : ℝ → ℝ) (hm : Continuous m)
    (hM : ∀ ell : ℝ, m ell =
      (∫ t : ℝ, (f t : ℂ) * Complex.exp (-Complex.I * laplaceParameter ell * (t : ℂ))).re)
    (k : ℝ → ℝ) (hk : Continuous k) (hmk : ∀ x > 0, k x = m (x⁻¹-1))
    (u v : Q → ℂ) (hu : Continuous u) (hv : Continuous v)
    (M N : ℝ) (hMu : ∀ q : Q, ‖u q‖ ≤ M) (hNv : ∀ q : Q, ‖v q‖ ≤ N)
    (hU : MemLp u 2 μ) (hV : MemLp v 2 μ) :
    inner ℂ (hV.toLp v) (darbouxRealCfc k R (hU.toLp u)) =
      ∫ q : Q, inner ℂ (v q) (∫ q' : Q, (orbitAbelKernel l.group f q q' : ℂ) * u q' ∂μ) ∂μ := by
  have hS (x : H) : ContinuousOn (fun t => S t x) (Ici 0) :=
    (originalNativeSphericalAverage_continuous Γ l x).continuousOn
  have hContract (t : ℝ) (_ : 0 ≤ t) (v : H) : ‖S t v‖ ≤ ‖v‖ := by
    let U := nativeSphericalAreaL2Equiv Γ l
    change ‖U.symm (actualSphericalAverage Γ t (U v))‖ ≤ ‖v‖
    rw [U.symm.norm_map, ← U.norm_map v]
    exact norm_actualSphericalAverage_apply_le Γ t (U v)
  have hGraph (t : ℝ) (ht : 0 ≤ t) (x : H × H) (hx : x ∈ Core) :
      (S t x.1, S t x.2) ∈ (L).graph := by
    rw [ActualOperator.laplacian_graph]
    apply (ActualOperator.compactCoreGraph l.group).le_topologicalClosure
    rcases eq_or_lt_of_le ht with hZero | hPos
    · rw [← hZero, originalNativeSphericalAverage_zero, originalNativeSphericalAverage_zero]
      exact hx
    · exact originalNativeSphericalAverage_core_commutes Γ l hPos x hx
  have hVolterra := nativeDarboux_core_volterra_of_matrix_divergence l.group S hS
    (originalNativeSphericalAverage_zero Γ l) (by
      intro x hx y hy
      let q (t : ℝ) := inner ℂ x.1 (S t y.1)
      have h := originalNativeSphericalAverage_weak_darboux_path Γ l x y hx hy
      exact ⟨deriv q, h.1.continuousOn, fun t _ => h.2.1 t, h.2.2⟩)
  have hWeight : ContinuousOn (actualAbelRadialWeight f) (Ici 0) :=
    (continuous_const.mul Real.continuous_sinh).continuousOn.mul
      (radialKernel_continuousOn_physical f hSmooth hEven T hT hf)
  have hA := original_weighted_core_path_eq_shifted_cfc l.group hG R hR hRange hShift hInv
    S hS hContract
    hGraph hVolterra hT _ hWeight m hm
    (fun ell => (actual_abel_radial_multiplier f hSmooth hSupport hEven hT hf ell).trans (hM ell).symm)
    k hk hmk (hU.toLp u)
  have hKernel := originalNativeSphericalAverage_weighted_inner_eq_full_kernel Γ l f hSmooth
    hEven hT hf u v hu hv M N hMu hNv hU hV (hS (hU.toLp u))
  rwa [hA] at hKernel

end Original

end WP.V5.AmbientSpectral
