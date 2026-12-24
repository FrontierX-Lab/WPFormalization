import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelBoundaryMass
import Papers.WP.Proof.Spectral.Funnel.Energy.HalfLinePhase

/-! Homogeneous Dirichlet uniqueness at and below the quarter threshold
on the full physical period-one cell, including the angular zero mode. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Filter
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- Recover pointwise zero from the actual continuous period-one section.
Completeness is on all integer modes, with both period-cell endpoints. -/
private theorem periodic_eq_zero_of_square_integral_eq_zero
    (f : ℝ → ℂ) (hf : Continuous f) (hPeriod : Function.Periodic f 1)
    (hMass : (∫ t in Ico (0:ℝ) 1, ‖f t‖ ^ 2) = 0) :
    ∀ t, f t = 0 := by
  let g (t : ℝ) := ‖f t‖ ^ 2
  have hg : Continuous g := hf.norm.pow 2
  have hI : IntegrableOn g (Ico (0:ℝ) 1) :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hAE := (integral_eq_zero_iff_of_nonneg (μ := volume.restrict (Ico (0:ℝ) 1))
    (fun t => sq_nonneg ‖f t‖) hI).mp hMass
  have hNull : (volume.restrict (Ico (0:ℝ) 1)) {t | ¬ g t = 0} = 0 := ae_iff.mp hAE
  have hInterior : Ioo (0:ℝ) 1 ⊆ {t | f t = 0} := by
    intro t ht
    by_contra h
    let U := {x | 0 < g x} ∩ Ioo (0:ℝ) 1
    have hU : IsOpen U := (isOpen_lt continuous_const hg).inter isOpen_Ioo
    have htU : t ∈ U := ⟨sq_pos_of_pos (norm_pos_iff.mpr h),ht⟩
    have hUZ := measure_mono_null (μ := volume.restrict (Ico (0:ℝ) 1))
      (show U ⊆ {x | ¬g x = 0} from fun _ hx => hx.1.ne') hNull
    rw [Measure.restrict_apply hU.measurableSet,
      inter_eq_left.mpr (inter_subset_right.trans Ioo_subset_Ico_self)] at hUZ
    exact (hU.measure_pos volume ⟨t,htU⟩).ne' hUZ
  have hClosed := isClosed_eq hf (continuous_const : Continuous (fun _ : ℝ => (0:ℂ)))
  have hIcc := closure_minimal hInterior hClosed
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hIcc
  intro t
  let h : 0 < (1:ℝ) := by norm_num
  have ht : toIcoMod h 0 t ∈ Ico (0:ℝ) 1 := toIcoMod_mem_Ico' h t
  have hZero := hIcc (Ico_subset_Icc_self ht)
  change f (toIcoMod h 0 t) = 0 at hZero
  have hx : f (toIcoMod h 0 t) = f t := hPeriod.sub_zsmul_eq (toIcoDiv h 0 t)
  exact hx ▸ hZero

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_funnel_mode_comparison_and_phase
    (u : ActualPDE.Surface Γ → ℂ) (β : ℝ) (hβ : β ≤ 1/4)
    (hu : ActualPDE.IsEigenSection Γ β u) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (a : ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1)))
    (m : ℤ) :
    let s := translationLength (γ : SL(2, ℝ))
    let w := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let b := fun r => Real.sqrt (s * Real.cosh r) • actualRadialCoefficient w m r
    (∀ r ≥ a, ∀ t ≥ r, ‖b t‖ ≤ Real.exp (-Real.sqrt (1/4-β)*(t-r))* ‖b r‖) ∧
      (β < 1/4 → (∀ r ≥ a, b r ≠ 0 → ∀ t ≥ r, 0 < (b t / b r).re ∧ (b t / b r).im = 0)) := by
  dsimp only
  let k := Real.sqrt (1/4-β)
  let s := translationLength (γ : SL(2, ℝ))
  let w := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
  let b := fun r => Real.sqrt (s * Real.cosh r) • actualRadialCoefficient w m r
  let C := 1/4 + 4 * Real.pi ^ 2 * (m : ℝ)^2 / s^2
  let q (r : ℝ) := k^2 + C/Real.cosh r^2
  have hs : 0 < s := translationLength_pos _ hγ
  have hk : (1/4:ℝ)-k^2 = β := by
    dsimp only [k]
    rw [Real.sq_sqrt (sub_nonneg.mpr hβ)]
    ring
  have hEig : ActualPDE.IsEigenSection Γ (1/4-k^2) u := hk.symm ▸ hu
  have hb := conjugated_mode_contDiff_two s hs w
    (actual_fermi_pullback_contDiff Γ u β hu (conjugator γ hγ) s hs) m
  have hb' : Differentiable ℝ (deriv b) := by
    change ContDiff ℝ 2 b at hb
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hb
    exact hb.2.2.differentiable (by simp)
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  have hq (r : ℝ) : 0 < C/Real.cosh r^2 := div_pos hC (sq_pos_of_pos (Real.cosh_pos r))
  have hODE (r : ℝ) : deriv (deriv b) r = q r • b r := by
    have h := actual_eigenfunction_mode_K13 Γ u k hEig γ hγ m r
    change -deriv (deriv b) r + q r • b r = 0 at h
    rw [add_comm, ← sub_eq_add_neg] at h
    exact (sub_eq_zero.mp h).symm
  have hL2 := actual_mode_halfLine_L2_of_injective_cell Γ u β hu γ hγ m a hinj
  refine ⟨halfLine_mode_exponential_decay_of_positive_potential b q a k
    (hb.differentiable (by norm_num)) hb'
    (fun r _ => le_add_of_nonneg_right (hq r).le)
    (fun r _ => add_pos_of_nonneg_of_pos (sq_nonneg k) (hq r))
    (fun r _ => hODE r) hL2, ?_⟩
  intro hβ'
  have hkPos : 0 < k := Real.sqrt_pos.mpr (sub_pos.mpr hβ')
  have hQ (r : ℝ) (_hr : a ≤ r) : k^2 ≤ q r ∧ q r ≤ k^2+C := by
    have hcosh : 1 ≤ Real.cosh r^2 := by nlinarith [Real.one_le_cosh r]
    refine ⟨le_add_of_nonneg_right (hq r).le, add_le_add le_rfl ?_⟩
    exact (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos r))).mpr
      (le_mul_of_one_le_right hC.le hcosh)
  exact halfLine_mode_normalized_positive b q a k (k^2+C) hkPos (by positivity)
    (hb.differentiable (by norm_num)) hb' hQ (fun r _ => hODE r) hL2

/-- The exact physical Fourier mode comparison remains valid at β = 1/4.
At this endpoint the cosh potential is still strictly positive on every
finite radial coordinate. -/
theorem actual_funnel_mode_comparison_at_or_below_quarter
    (u : ActualPDE.Surface Γ → ℂ) (β : ℝ) (hβ : β ≤ 1/4)
    (hu : ActualPDE.IsEigenSection Γ β u) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (a : ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1)))
    (m : ℤ) :
    let s := translationLength (γ : SL(2, ℝ))
    let w := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let b := fun r => Real.sqrt (s * Real.cosh r) • actualRadialCoefficient w m r
    ∀ r ≥ a, ∀ t ≥ r, ‖b t‖ ≤ Real.exp (-Real.sqrt (1/4-β)*(t-r))* ‖b r‖ :=
  (actual_funnel_mode_comparison_and_phase Γ u β hβ hu γ hγ a hinj m).1

/-- The normalized nonzero original Fourier mode below the threshold is
strictly positive real at all later radii and the original mode tends to zero. -/
theorem actual_funnel_mode_normalized_positive
    (u : ActualPDE.Surface Γ → ℂ) (β : ℝ) (hβ : β < 1/4)
    (hu : ActualPDE.IsEigenSection Γ β u) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (a : ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1)))
    (m : ℤ) :
    let s := translationLength (γ : SL(2, ℝ))
    let w := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let b := fun r => Real.sqrt (s * Real.cosh r) • actualRadialCoefficient w m r
    (∀ r ≥ a, b r ≠ 0 → ∀ t ≥ r, 0 < (b t / b r).re ∧ (b t / b r).im = 0) ∧
      Tendsto b atTop (𝓝 0) := by
  dsimp only
  let k := Real.sqrt (1/4-β)
  have hk : 0 < k := Real.sqrt_pos.mpr (sub_pos.mpr hβ)
  obtain ⟨hComparison,hPhase⟩ := actual_funnel_mode_comparison_and_phase Γ u β hβ.le hu γ hγ a hinj m
  refine ⟨hPhase hβ, ?_⟩
  let s := translationLength (γ : SL(2, ℝ))
  let w := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
  let b := fun r => Real.sqrt (s * Real.cosh r) • actualRadialCoefficient w m r
  have hShift : Tendsto (fun t : ℝ => t-a) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-a) tendsto_id
  have hExp := (Real.tendsto_exp_atBot.comp (hShift.const_mul_atTop_of_neg (neg_neg_of_pos hk))).mul_const ‖b a‖
  refine squeeze_zero_norm' (a := fun t : ℝ => Real.exp (-k*(t-a))*‖b a‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop a] with t ht
    exact hComparison a le_rfl t ht
  · simpa only [zero_mul,Function.comp_apply] using hExp

/-- The full physical boundary-to-slice square-mass inequality. It keeps
the density s cosh r, all modes and the sharp coefficient one. -/
theorem actual_funnel_slice_mass_at_or_below_quarter
    (u : ActualPDE.Surface Γ → ℂ) (β : ℝ) (hβ : β ≤ 1/4)
    (hu : ActualPDE.IsEigenSection Γ β u) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (a : ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1))) :
    let s := translationLength (γ : SL(2, ℝ))
    let w := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let M := fun r => (s * Real.cosh r) * ∫ θ in Ico (0:ℝ) 1, ‖w (r,θ)‖ ^ 2
    ∀ r ≥ a, M r ≤ Real.exp (-2*Real.sqrt (1/4-β)*(r-a))*M a := by
  dsimp only
  let k := Real.sqrt (1/4-β)
  let s := translationLength (γ : SL(2, ℝ))
  let w := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
  let M := fun r => (s * Real.cosh r) * ∫ θ in Ico (0:ℝ) 1, ‖w (r,θ)‖ ^ 2
  let D (r : ℝ) (m : ℤ) := ‖Real.sqrt (s * Real.cosh r) • actualRadialCoefficient w m r‖ ^ 2
  have hs := translationLength_pos _ hγ
  have hw := (actual_fermi_pullback_contDiff Γ u β hu (conjugator γ hγ) s hs).continuous
  have hSum (r : ℝ) : HasSum (D r) (M r) := conjugated_angular_mass_parseval s hs w hw r
  intro r hr
  change M r ≤ Real.exp (-2*k*(r-a))*M a
  let E := Real.exp (-2*k*(r-a))
  have hWeighted := (hSum a).mul_left E
  rw [←(hSum r).tsum_eq,←hWeighted.tsum_eq]
  refine (hSum r).summable.tsum_le_tsum (fun m => ?_) hWeighted.summable
  have hMode := actual_funnel_mode_comparison_at_or_below_quarter Γ u β hβ hu γ hγ a hinj m
    a le_rfl r hr
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hMode 2
  have hE : Real.exp (-k*(r-a))^2 = E := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  simpa only [D, k, mul_pow, hE] using hSq

/-- A zero physical L² trace forces the entire actual funnel eigensection
to vanish at or below the quarter threshold. The result is pointwise and
applies on the closed tail, without choosing an a.e. representative. -/
theorem actual_funnel_eigenfunction_zero_of_dirichlet_trace
    (u : ActualPDE.Surface Γ → ℂ) (β : ℝ) (hβ : β ≤ 1/4)
    (hu : ActualPDE.IsEigenSection Γ β u) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (a : ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1))) :
    let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
    (∫ θ in Ico (0:ℝ) 1, ‖u (OrbitSurface.projection Γ (e (a,θ)))‖ ^ 2) = 0 →
      ∀ z ∈ OrbitSurface.projection Γ '' (e '' (Ici a ×ˢ Ico (0:ℝ) 1)), u z = 0 := by
  dsimp only
  let s := translationLength (γ : SL(2, ℝ))
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  let w := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
  have hs := translationLength_pos _ hγ
  have hw := (actual_fermi_pullback_contDiff Γ u β hu (conjugator γ hγ) s hs).continuous
  have hPull (p : ℝ × ℝ) : u (OrbitSurface.projection Γ (e p)) = w p := by
    have hEq : e p = conjugator γ hγ • fermiPoint p.1 (s*p.2) := by
      let A := axialFermiChart (γ : SL(2, ℝ)) hγ
      apply A.injective
      change A (A.symm p) = A (conjugator γ hγ • fermiPoint p.1 (s*p.2))
      rw [A.apply_symm_apply]
      exact (axialFermiChart_frame (γ : SL(2, ℝ)) hγ p).symm
    rw [hEq]
    rfl
  intro hZero
  have hZero' : (∫ θ in Ico (0:ℝ) 1, ‖w (a,θ)‖^2) = 0 := by
    change (∫ θ in Ico (0:ℝ) 1, ‖u (OrbitSurface.projection Γ (e (a,θ)))‖^2) = 0 at hZero
    simp_rw [hPull] at hZero
    exact hZero
  rintro _ ⟨_,⟨⟨r,t⟩,hrt,rfl⟩,rfl⟩
  have hSlice := actual_funnel_slice_mass_at_or_below_quarter Γ u β hβ hu γ hγ a hinj r hrt.1
  dsimp only at hSlice
  change (s * Real.cosh r) * (∫ θ in Ico (0:ℝ) 1, ‖w (r,θ)‖^2) ≤
    Real.exp (-2*Real.sqrt (1/4-β)*(r-a)) *
      ((s*Real.cosh a) * (∫ θ in Ico (0:ℝ) 1, ‖w (a,θ)‖^2)) at hSlice
  rw [hZero',mul_zero,mul_zero] at hSlice
  have hIntZero : (∫ θ in Ico (0:ℝ) 1, ‖w (r,θ)‖^2) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hSlice (mul_pos hs (Real.cosh_pos r)))
      (integral_nonneg (fun _ => sq_nonneg _))
  rw [hPull]
  exact periodic_eq_zero_of_square_integral_eq_zero _ (hw.comp (continuous_const.prodMk continuous_id))
    (actual_quotient_Fermi_periodic Γ u γ hγ r) hIntZero t

end WP.V5.Spectral.FunnelModes
