import Papers.WP.Proof.Spectral.Huang.AmbientSource.PeriodizedAbelKernel
import Papers.WP.Proof.Spectral.Huang.AmbientSource.CompactOrbitCount
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform boundedness of the literal even-test Abel kernel. The vanishing
of the odd first derivative at zero also handles the central radius. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open WP.V5.Spectral.DetectorProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open MeasureTheory Filter Set
open scoped _root_.Topology ENNReal MatrixGroups UpperHalfPlane

private theorem even_deriv_at_zero (f : ℝ → ℝ) (hEven : Function.Even f)
    (hf : DifferentiableAt ℝ f 0) : deriv f 0 = 0 := by
  have hf0 : HasDerivAt f (deriv f 0) (-(0:ℝ)) := by simpa only [neg_zero] using hf.hasDerivAt
  have h := hf0.scomp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have hfun : (fun x : ℝ => f (-x)) = f := funext hEven
  change HasDerivAt (fun x : ℝ => f (-x)) ((-1:ℝ) * deriv f 0) 0 at h
  rw [hfun] at h
  linarith [hf.hasDerivAt.unique h]

private theorem integrable_sinh_abel_on (ρ T : ℝ) (hρ : 0 ≤ ρ) (hT : ρ < T) :
    let F := fun t => Real.sinh t / Real.sqrt (Real.cosh t-Real.cosh ρ)
    IntegrableOn F (Ioo ρ T) ∧
      (∫ t in Ioo ρ T, F t) = 2*Real.sqrt (Real.cosh T-Real.cosh ρ) := by
  dsimp only
  let g := fun t => Real.sqrt (Real.cosh t-Real.cosh ρ)
  let F := fun t => Real.sinh t / Real.sqrt (Real.cosh t-Real.cosh ρ)
  let g' := fun t => Real.sinh t/(2*Real.sqrt (Real.cosh t-Real.cosh ρ))
  have hPos (t : ℝ) (ht : ρ < t) : 0 < Real.cosh t-Real.cosh ρ :=
    sub_pos.mpr (Real.cosh_strictMonoOn hρ (hρ.trans ht.le) ht)
  have hD : ∀ t ∈ Ioo ρ T, HasDerivWithinAt g (g' t) (Ioo ρ T) t := by
    intro t ht
    exact (((Real.hasDerivAt_cosh t).sub_const (Real.cosh ρ)).sqrt (hPos t ht.1).ne').hasDerivWithinAt
  have hm : StrictMonoOn g (Ici ρ) := by
    intro x hx y hy hxy
    exact Real.sqrt_lt_sqrt (sub_nonneg.mpr (Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg hρ,abs_of_nonneg (hρ.trans hx)]; exact hx)))
        (sub_lt_sub_right (Real.cosh_strictMonoOn (hρ.trans hx) (hρ.trans hy) hxy) _)
  have hInj : InjOn g (Ioo ρ T) := (hm.mono (fun _ hx => hx.1.le)).injOn
  have hImg : g '' Ioo ρ T = Ioo 0 (g T) := by
    have hgc : Continuous g := by unfold g; fun_prop
    have h0 : g ρ = 0 := by simp [g]
    apply Set.Subset.antisymm
    · rintro s ⟨t,ht,rfl⟩
      exact ⟨h0.symm ▸ hm (mem_Ici.mpr le_rfl) ht.1.le ht.1,hm ht.1.le hT.le ht.2⟩
    · intro s hs
      have hs' : s ∈ Icc (g ρ) (g T) := by simpa only [h0] using Ioo_subset_Icc_self hs
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc hT.le hgc.continuousOn hs'
      have htρ : ρ < t := lt_of_le_of_ne ht.1 (by
        intro h
        rw [← h,h0] at he
        exact hs.1.ne' he.symm)
      have htT : t < T := lt_of_le_of_ne ht.2 (by
        intro h
        rw [h] at he
        exact hs.2.ne he.symm)
      exact ⟨t,⟨htρ,htT⟩,he⟩
  have hW : ∀ᵐ t ∂volume.restrict (Ioo ρ T), |g' t| = (1/2:ℝ)*F t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [abs_of_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (hρ.trans ht.1.le)) (by positivity))]
    dsimp [g',F]
    ring
  have hI := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hD hInj
    (fun _ : ℝ => (1:ℝ))
  have hEq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hD hInj (fun _ : ℝ => (1:ℝ))
  simp only [hImg,smul_eq_mul,mul_one] at hI hEq
  have hgT : 0 < g T := Real.sqrt_pos.mpr (hPos T hT)
  have hC : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 (g T)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hHalf : IntegrableOn (fun t => (1/2:ℝ)*F t) (Ioo ρ T) := (hI.mp hC).congr hW
  refine ⟨?_,?_⟩
  · have hDouble : (fun t => 2*((1/2:ℝ)*F t)) = F := by
      funext t
      ring
    have hi := hHalf.const_mul (2:ℝ)
    rw [hDouble] at hi
    exact hi
  · have hLen : (∫ _ : ℝ in Ioo 0 (g T), (1:ℝ)) = g T := by
      simp [Measure.real_def,Real.volume_Ioo,ENNReal.toReal_ofReal hgT.le]
    rw [integral_congr_ae hW,integral_const_mul,hLen] at hEq
    change (∫ t in Ioo ρ T, F t) = 2*g T
    linarith only [hEq]

private theorem even_test_derivative_le_sinh (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hEven : Function.Even f)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc 0 T, ‖deriv f t‖ ≤ D * Real.sinh t := by
  have hF : Differentiable ℝ f := hSmooth.differentiable (by simp)
  have hDSmooth := (contDiff_infty_iff_deriv.mp hSmooth).2
  have hDF : Differentiable ℝ (deriv f) := hDSmooth.differentiable (by simp)
  have hDDF : Continuous (deriv (deriv f)) := hDSmooth.continuous_deriv (by simp)
  have hCompact := isCompact_Icc (a := (0:ℝ)) (b := T) |>.image (hDDF.norm)
  obtain ⟨C,hC⟩ := hCompact.bddAbove
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  have hDeriv (t : ℝ) (ht : t ∈ Icc 0 T) : ‖deriv f t‖ ≤ D*Real.sinh t := by
    have h0 := even_deriv_at_zero f hEven (hF 0)
    have hM := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le (fun x _ => hDF x)
      (fun x hx => (hC (Set.mem_image_of_mem _ hx)).trans (le_max_left C 0)) ⟨le_rfl,hT⟩ ht
    rw [h0,sub_zero,sub_zero,Real.norm_of_nonneg ht.1] at hM
    exact hM.trans (mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr ht.1) hD)
  exact ⟨D,hD,hDeriv⟩

/-- The actual inverse Abel integral is uniformly bounded in every physical
radius, with no removal of the central point. -/
theorem radialKernel_uniform_bound (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hEven : Function.Even f)
    (T : ℝ) (hT : 0 ≤ T) (hf : ∀ t > T, f t = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ ≥ 0, ‖radialKernel f ρ‖ ≤ M := by
  obtain ⟨D,hD,hDeriv⟩ := even_test_derivative_le_sinh f hSmooth hEven T hT
  let A := (1/(Real.sqrt 2 * Real.pi))
  refine ⟨A*(D*(2*Real.sqrt (Real.cosh T))),by dsimp [A]; positivity,?_⟩
  intro ρ hρ
  by_cases hTail : T ≤ ρ
  · rw [radialKernel_zero_outside f T hf hTail,norm_zero]
    dsimp [A]
    positivity
  have hR : ρ < T := lt_of_not_ge hTail
  let G := fun t => deriv f t/Real.sqrt (Real.cosh t-Real.cosh ρ)
  let F := fun t => Real.sinh t / Real.sqrt (Real.cosh t-Real.cosh ρ)
  have hFu : (∫ t in Ioi ρ, G t) = ∫ t in Ioo ρ T, G t := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    have hAE : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), t ≠ T := by
      rw [ae_iff]
      simp
    filter_upwards [hAE] with t htT
    by_cases htρ : ρ < t
    · by_cases ht : t < T
      · simp [htρ,ht]
      · have hgt : T < t := lt_of_le_of_ne (le_of_not_gt ht) htT.symm
        have hZero : deriv f t = 0 := by
          have he : f =ᶠ[𝓝 t] fun _ => (0:ℝ) :=
            mem_of_superset (Ioi_mem_nhds hgt) (fun x hx => hf x hx)
          rw [he.deriv_eq,deriv_const]
        simp [htρ,ht,G,hZero]
    · simp [htρ]
  have hBound : ∀ᵐ t ∂volume.restrict (Ioo ρ T), ‖G t‖ ≤ D*F t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hd := hDeriv t ⟨hρ.trans ht.1.le,ht.2.le⟩
    dsimp [F,G]
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),← mul_div_assoc]
    exact div_le_div_of_nonneg_right hd (Real.sqrt_nonneg _)
  have hFish := integrable_sinh_abel_on ρ T hρ hR
  have hDFish : IntegrableOn (fun t => D*F t) (Ioo ρ T) := hFish.1.const_mul D
  have hGMeas : Measurable G := by have hd := hSmooth.continuous_deriv (by simp); unfold G; fun_prop
  have hG : IntegrableOn G (Ioo ρ T) := hDFish.mono' hGMeas.aestronglyMeasurable hBound
  have hSqrt : Real.sqrt (Real.cosh T-Real.cosh ρ) ≤ Real.sqrt (Real.cosh T) :=
    Real.sqrt_le_sqrt (sub_le_self _ (Real.cosh_pos _).le)
  have hNorm : ‖(∫ t in Ioo ρ T, G t)‖ ≤ D*(2*Real.sqrt (Real.cosh T)) := by
    calc
      _ ≤ ∫ t in Ioo ρ T, ‖G t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioo ρ T, D*F t := integral_mono_ae hG.norm hDFish hBound
      _ = D*(2*Real.sqrt (Real.cosh T-Real.cosh ρ)) := by rw [integral_const_mul,hFish.2]
      _ ≤ _ := by gcongr
  unfold radialKernel
  change ‖-A*(∫ t in Ioi ρ, G t)‖ ≤ _
  rw [hFu,norm_mul,norm_neg,Real.norm_of_nonneg (by dsimp [A]; positivity : 0 ≤ A)]
  exact mul_le_mul_of_nonneg_left hNorm (by dsimp [A]; positivity)

private theorem radialKernel_eq_regularized_integral (f : ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    radialKernel f ρ = -(1/(Real.sqrt 2*Real.pi)) *
      ∫ t in Ioi (0:ℝ), 2*deriv f (Real.arcosh (Real.cosh ρ + t^2)) /
        Real.sinh (Real.arcosh (Real.cosh ρ + t^2)) := by
  let g := fun u => Real.sqrt (Real.cosh u-Real.cosh ρ)
  let dg := fun u => Real.sinh u / (2*Real.sqrt (Real.cosh u-Real.cosh ρ))
  let F := fun t => 2*deriv f (Real.arcosh (Real.cosh ρ + t^2)) /
    Real.sinh (Real.arcosh (Real.cosh ρ + t^2))
  have hC (u : ℝ) (hu : ρ < u) : Real.cosh ρ < Real.cosh u :=
    Real.cosh_strictMonoOn hρ (hρ.trans hu.le) hu
  have hgImage : g '' Ioi ρ = Ioi (0:ℝ) := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact Real.sqrt_pos.mpr (sub_pos.mpr (hC u hu))
    · intro ht
      let x := Real.cosh ρ+t^2
      have hx : Real.cosh ρ < x := lt_add_of_pos_right _ (sq_pos_of_pos ht)
      have hx₀ : 1 ≤ x := (Real.one_le_cosh _).trans hx.le
      have he : Real.cosh (Real.arcosh x) = x := Real.cosh_arcosh hx₀
      refine ⟨Real.arcosh x, ?_, ?_⟩
      · apply (Real.cosh_strictMonoOn.lt_iff_lt hρ (Real.arcosh_nonneg hx₀)).mp
        rwa [he]
      · dsimp [g]
        rw [he]
        dsimp [x]
        rw [add_sub_cancel_left,Real.sqrt_sq ht.le]
  have hInj : InjOn g (Ioi ρ) := by
    intro u hu v hv huv
    have hEq := congrArg (fun x : ℝ => x^2) huv
    dsimp [g] at hEq
    rw [Real.sq_sqrt (sub_nonneg.mpr (hC u hu).le),
      Real.sq_sqrt (sub_nonneg.mpr (hC v hv).le)] at hEq
    exact Real.cosh_strictMonoOn.injOn (hρ.trans hu.le) (hρ.trans hv.le) (sub_left_injective hEq)
  have hDeriv (u : ℝ) (hu : u ∈ Ioi ρ) : HasDerivWithinAt g (dg u) (Ioi ρ) u :=
    (((Real.hasDerivAt_cosh u).sub_const (Real.cosh ρ)).sqrt
      (sub_ne_zero.mpr (hC u hu).ne')).hasDerivWithinAt
  have hSub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInj F
  rw [hgImage] at hSub
  unfold radialKernel
  congr 1
  rw [hSub]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu₀ : 0 < u := hρ.trans_lt hu
  have hS : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu₀
  have hD : 0 < Real.sqrt (Real.cosh u-Real.cosh ρ) := Real.sqrt_pos.mpr (sub_pos.mpr (hC u hu))
  have hPoint : Real.arcosh (Real.cosh ρ + (g u)^2) = u := by
    dsimp [g]
    rw [Real.sq_sqrt (sub_nonneg.mpr (hC u hu).le),add_sub_cancel,Real.arcosh_cosh hu₀.le]
  rw [smul_eq_mul]
  change _ = |dg u| * F (g u)
  unfold F dg
  rw [hPoint,abs_of_nonneg (div_nonneg hS.le (by positivity))]
  field_simp [hD.ne',hS.ne']

/-- The actual inverse Abel kernel is continuous at all physical radii,
including the origin and the boundary of its compact support. -/
theorem radialKernel_continuousOn_physical (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hEven : Function.Even f)
    (T : ℝ) (hT : 0 ≤ T) (hf : ∀ t > T, f t = 0) :
    ContinuousOn (radialKernel f) (Ici 0) := by
  obtain ⟨D,hD,hDeriv⟩ := even_test_derivative_le_sinh f hSmooth hEven T hT
  let R := Real.sqrt (Real.cosh T)+1
  let F (ρ t : ℝ) := 2*deriv f (Real.arcosh (Real.cosh ρ+t^2)) /
    Real.sinh (Real.arcosh (Real.cosh ρ+t^2))
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let bound := (Iio R).indicator (fun _ => 2*D)
  have hDf := hSmooth.continuous_deriv (by simp)
  have hZero (u : ℝ) (hu : T < u) : deriv f u = 0 := by
    have he : f =ᶠ[𝓝 u] fun _ => (0:ℝ) := mem_of_superset (Ioi_mem_nhds hu) (fun x hx => hf x hx)
    rw [he.deriv_eq,deriv_const]
  have hPt (ρ : ℝ) {t : ℝ} (ht : 0 < t) : 1 < Real.cosh ρ + t^2 :=
    (Real.one_le_cosh _).trans_lt (lt_add_of_pos_right _ (sq_pos_of_pos ht))
  have hF : Continuous (fun ρ => ∫ t, F ρ t ∂μ) := by
    apply continuous_of_dominated (bound := bound)
    · intro ρ
      apply Measurable.aestronglyMeasurable
      unfold F
      have hc : Continuous (fun t : ℝ => Real.cosh ρ+t^2) := by fun_prop
      have haC : Continuous (fun t : ℝ => Real.arcosh (Real.cosh ρ+t^2)) := by
        rw [← continuousOn_univ]
        exact Real.continuousOn_arcosh.comp hc.continuousOn
          (fun t _ => (Real.one_le_cosh ρ).trans (le_add_of_nonneg_right (sq_nonneg t)))
      have ha := haC.measurable
      exact (measurable_const.mul (hDf.measurable.comp ha)).div (Real.continuous_sinh.measurable.comp ha)
    · intro ρ
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      let x := Real.cosh ρ+t^2
      let u := Real.arcosh x
      have hx : 1 < x := hPt ρ ht
      have hu : 0 < u := Real.arcosh_pos hx
      have hS : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
      by_cases htR : t < R
      · rw [show bound t = 2*D from indicator_of_mem (show t ∈ Iio R from htR) _]
        by_cases huT : u ≤ T
        · have hv := hDeriv u ⟨hu.le,huT⟩
          change ‖2*deriv f u / Real.sinh u‖ ≤ 2*D
          rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
            abs_of_pos hS,div_le_iff₀ hS]
          simpa only [mul_assoc,Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)
        · change ‖2*deriv f u / Real.sinh u‖ ≤ 2*D
          rw [hZero u (lt_of_not_ge huT),mul_zero,zero_div,norm_zero]
          positivity
      · have hs : Real.sqrt (Real.cosh T) < t := by
          exact (lt_add_of_pos_right _ zero_lt_one).trans_le (le_of_not_gt htR)
        have htSq := (sq_lt_sq₀ (Real.sqrt_nonneg _) ht.le).mpr hs
        rw [Real.sq_sqrt (Real.cosh_pos _).le] at htSq
        have huT : T < u := by
          apply (Real.cosh_strictMonoOn.lt_iff_lt hT hu.le).mp
          rw [show Real.cosh u = x from Real.cosh_arcosh hx.le]
          exact htSq.trans_le (le_add_of_nonneg_left (Real.cosh_pos _).le)
        change ‖2*deriv f u / Real.sinh u‖ ≤ bound t
        rw [hZero u huT,mul_zero,zero_div,norm_zero,show bound t = 0 from indicator_of_notMem (show t ∉ Iio R from htR) _]
    · rw [show bound = (Iio R).indicator (fun _ : ℝ => 2*D) from rfl,
        integrable_indicator_iff measurableSet_Iio]
      change Integrable _ ((volume.restrict (Ioi (0:ℝ))).restrict (Iio R))
      rw [Measure.restrict_restrict measurableSet_Iio,
        show Iio R ∩ Ioi (0:ℝ) = Ioo 0 R by ext t; exact and_comm]
      exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      apply continuous_iff_continuousAt.mpr
      intro ρ
      have hC : ContinuousAt (fun r : ℝ => Real.cosh r+t^2) ρ := by fun_prop
      have ha : ContinuousAt (fun r : ℝ => Real.arcosh (Real.cosh r+t^2)) ρ :=
        (Real.continuousOn_arcosh.continuousAt (Ici_mem_nhds (hPt ρ ht))).comp_of_eq hC rfl
      have hG : ContinuousAt (fun r : ℝ => deriv f (Real.arcosh (Real.cosh r+t^2))) ρ :=
        hDf.continuousAt.comp_of_eq ha rfl
      have hS : ContinuousAt (fun r : ℝ => Real.sinh (Real.arcosh (Real.cosh r+t^2))) ρ :=
        Real.continuous_sinh.continuousAt.comp_of_eq ha rfl
      exact (continuousAt_const.mul hG).div hS
        (Real.sinh_pos_iff.mpr (Real.arcosh_pos (hPt ρ ht))).ne'
  refine ((continuous_const : Continuous (fun _ : ℝ => -(1/(Real.sqrt 2*Real.pi)))).mul hF).continuousOn.congr ?_
  intro ρ hρ
  exact radialKernel_eq_regularized_integral f ρ hρ

/-- The actual compactly supported Abel test gives a continuous two-variable
kernel on the coherent quotient. -/
theorem continuous_orbitAbelKernel (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (f : ℝ → ℝ) (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hEven : Function.Even f)
    (T : ℝ) (hT : 0 ≤ T) (hf : ∀ t > T, f t = 0) :
    Continuous (fun p : OrbitSurface Γ × OrbitSurface Γ => orbitAbelKernel Γ f p.1 p.2) := by
  let π := OrbitSurface.isOpenQuotientMap_projection Γ
  apply (π.prodMap π).isQuotientMap.continuous_iff.mpr
  change Continuous (fun z : ℍ × ℍ => periodizedAbelKernel Γ f z.1 z.2)
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨s, hs⟩ := periodizedAbelKernel_local_finite Γ f T hf z.1 z.2
  have hRadius := radialKernel_continuousOn_physical f hSmooth hEven T hT hf
  have hFinite : Continuous (fun p : ℍ × ℍ =>
      ∑ γ ∈ s, radialKernel f (dist p.1 ((γ : SL(2,ℝ)) • p.2))) := by
    apply continuous_finsetSum
    intro γ _
    exact hRadius.comp_continuous (by fun_prop) (fun _ => dist_nonneg)
  apply hFinite.continuousAt.congr
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds z.1 zero_lt_one)
    (Metric.ball_mem_nhds z.2 zero_lt_one)] with p hp
  exact (hs p.1 hp.1 p.2 hp.2).symm

/-- A single bound controls the original diagonal at every lift above the
same actual compact quotient set. -/
theorem periodizedAbelKernel_diagonal_bound (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hEven : Function.Even f)
    (T : ℝ) (hT : 0 ≤ T) (hf : ∀ t > T, f t = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, OrbitSurface.projection Γ z ∈ K →
      ‖periodizedAbelKernel Γ f z z‖ ≤ M := by
  classical
  obtain ⟨C,hC,hBound⟩ := radialKernel_uniform_bound f hSmooth hEven T hT hf
  obtain ⟨N,hN⟩ := compact_native_displacement_count_bound Γ K hK T
  refine ⟨(N:ℝ)*C,by positivity,?_⟩
  intro z hz
  let S := {a : Γ | dist z ((a : SL(2,ℝ)) • z) ≤ T}
  let hS := finite_bounded_deck_displacement Γ z T
  let s := hS.toFinset
  have hCard : s.card ≤ N := by
    have he : s.card = Nat.card S := (Set.ncard_eq_toFinset_card S hS).symm
    rw [he]
    exact hN z hz
  have hSum : periodizedAbelKernel Γ f z z =
      ∑ a ∈ s, radialKernel f (dist z ((a : SL(2,ℝ)) • z)) := by
    unfold periodizedAbelKernel
    apply tsum_eq_sum
    intro a ha
    apply radialKernel_zero_outside f T hf
    exact le_of_not_ge (fun h => ha (hS.mem_toFinset.mpr h))
  rw [hSum]
  calc
    _ ≤ ∑ a ∈ s, ‖radialKernel f (dist z ((a : SL(2,ℝ)) • z))‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ s, C := Finset.sum_le_sum (fun _ _ => hBound _ dist_nonneg)
    _ = (s.card:ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hC

end WP.V5.AmbientSpectral
