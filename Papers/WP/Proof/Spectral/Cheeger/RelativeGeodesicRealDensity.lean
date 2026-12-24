import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDoubleApproximation
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothLimit
import Papers.WP.Proof.Spectral.NormalWeakH1LinearOperations.Distribution

/-! From a real function's genuine continuation on the double, the real
parts of the smooth approximants recover the original variance inequality. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter MeasureTheory Set
open scoped _root_.Topology ENNReal NNReal UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving

private def realProjection : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

private theorem domainPlaneLift_realProjection
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hI : (interior C).Nonempty) (u : Space Γ C → ℂ) :
    domainPlaneLift Γ C hI (realProjection ∘ u) =
      realProjection ∘ domainPlaneLift Γ C hI u := by
  funext p
  by_cases hp : 0 < p.2 <;> simp [hp, domainPlaneLift]

/-- Taking the actual real component contracts the original weak energy,
including in the absence of a previously chosen gradient representative. -/
theorem domainWeakEnergy_real_part_le
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hI : (interior C).Nonempty) (u : Space Γ C → ℂ) :
    domainWeakEnergy Γ C hI (fun x => ((u x).re : ℂ)) ≤ domainWeakEnergy Γ C hI u := by
  refine le_iInf fun gx => le_iInf fun gy => le_iInf fun hw => ?_
  have hwR : WeakGradientOn (planeInterior C)
      (domainPlaneLift Γ C hI (realProjection ∘ u))
      (realProjection ∘ gx) (realProjection ∘ gy) := by
    rw [domainPlaneLift_realProjection]
    exact WP.V5.Spectral.WeakLinear.weak_real_part (planeInterior_isOpen C) hw
  have hR : domainWeakEnergy Γ C hI (fun x => ((u x).re : ℂ)) ≤
      domainGradientEnergy Γ C (realProjection ∘ gx) (realProjection ∘ gy) := by
    unfold domainWeakEnergy
    exact iInf_le_of_le _ (iInf_le_of_le _ (iInf_le _ hwR))
  refine hR.trans ?_
  unfold domainGradientEnergy
  apply lintegral_mono
  intro p
  simp only [Function.comp_apply, realProjection, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.norm_real, Real.norm_eq_abs]
  gcongr <;> exact Complex.abs_re_le_norm _

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "ι" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "μ" => canonicalArea Γ C
local notation "V" => fun v : Space Γ C → ℂ =>
  ∫⁻ x, ENNReal.ofReal (‖v x - (⨍ y, v y ∂μ)‖ ^ 2) ∂μ

/-- A smooth real test inequality implies the same original variance
inequality for all finite-energy real weak functions that admit the specified
finite-energy continuation on the actual even double. The test may use
the smooth representative on that same double. -/
theorem finiteCut_real_weak_variance_of_smooth_double_extension {k : ℝ≥0∞} (hk : k ≠ ⊤) :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∀ (hTest : ∀ (u : Space Γ C → ℝ) {K : ℝ≥0},
      HasCompactSupport u → LipschitzWith K u →
      ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fun x => (u x : ℂ))) (planeInterior C) →
      (∃ v : OrbitSurface E → ℂ,
        ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift E v) ActualPDE.upperHalfPlaneSet ∧
        u = (fun x => (v (ι x)).re)) →
      k * V (fun x => (u x : ℂ)) ≤ domainWeakEnergy Γ C hI (fun x => (u x : ℂ))),
    ∀ (_hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph E))
      (f : Space Γ C → ℝ) (hfL2 : MemLp f 2 μ) (gx gy : Plane → ℂ),
      WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (fun x => (f x : ℂ))) gx gy →
      domainGradientEnergy Γ C gx gy ≠ ⊤ →
      ∀ (v : OrbitSurface E → ℂ) (_hv : MemLp v 2 (OrbitSurface.area E)),
      weakEnergy E v < ⊤ →
      (∀ x : Space Γ C, v (ι x) = (f x : ℂ)) →
      k * V (fun x => (f x : ℂ)) ≤ domainGradientEnergy Γ C gx gy := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  intro hTest hG f hfL2 gx gy hw hfin v hv hvE hRest
  let u : Space Γ C → ℂ := fun x => (f x : ℂ)
  have hu : MemLp u 2 μ := Complex.ofRealCLM.comp_memLp' hfL2
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr
    (finiteCutQuotientSurface Δ hf F hs hd z hz).finite_area⟩
  obtain ⟨fs, hfs, hmass, herror, hDouble⟩ :=
    finiteCut_smooth_approximation_with_double_tests Δ hf F hs hd z hz hG v hv hvE
  have hRestDiff (n : ℕ) : (fun p : Space Γ C => v (ι p) - fs n p) = u - fs n := by
    funext p
    rw [Pi.sub_apply, hRest]
  simp only [hRestDiff] at hmass herror
  let tests : ℕ → Space Γ C → ℂ := fun n => realProjection ∘ fs n
  have hmem (n : ℕ) : MemLp (tests n) 2 μ :=
    realProjection.comp_memLp' (hfs n).2.1
  have hsmooth (n : ℕ) : ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (tests n)) (planeInterior C) := by
    change ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (realProjection ∘ fs n)) _
    rw [domainPlaneLift_realProjection]
    exact realProjection.contDiff.comp_contDiffOn (hfs n).2.2.1
  have hfinite (n : ℕ) : domainWeakEnergy Γ C hI (tests n) < ⊤ :=
    (domainWeakEnergy_real_part_le Γ C hI (fs n)).trans_lt (hfs n).2.2.2.1
  have hdiff (n : ℕ) : u - tests n = realProjection ∘ (u - fs n) := by
    funext x
    simp [u, tests, realProjection, Complex.sub_re, Complex.ofReal_sub]
  have hl2 : Tendsto (fun n => eLpNorm (u - tests n) 2 μ) atTop (𝓝 0) := by
    apply tendsto_const_nhds.squeeze hmass (fun _ => bot_le)
    intro n
    apply eLpNorm_mono_ae (hu.sub (hmem n)).aestronglyMeasurable
    filter_upwards with x
    rw [hdiff]
    change ‖(((u - fs n) x).re : ℂ)‖ ≤ ‖(u - fs n) x‖
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm ((u - fs n) x)
  have he : Tendsto (fun n => domainWeakEnergy Γ C hI (u - tests n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.squeeze herror (fun _ => bot_le)
    intro n
    change domainWeakEnergy Γ C hI (u - tests n) ≤ domainWeakEnergy Γ C hI (u - fs n)
    rw [hdiff]
    exact domainWeakEnergy_real_part_le Γ C hI (u - fs n)
  apply finiteCut_weak_variance_bound_of_smooth_limits Γ C hI
    (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    hu hw hfin tests hmem hsmooth hfinite hl2 he hk
  intro n
  obtain ⟨K, hLip, _⟩ := (hfs n).2.2.2.2
  obtain ⟨v, hv, hvRest⟩ := hDouble n
  refine hTest (fun x => (fs n x).re) ((hfs n).1.comp_left Complex.zero_re)
    hLip (hsmooth n) ⟨v, hv, ?_⟩
  rw [hvRest]
  rfl

/-- A smooth real test inequality implies the same original variance
inequality for all finite-energy real weak functions that admit the specified
finite-energy continuation on the actual even double. -/
theorem finiteCut_real_weak_variance_of_double_extension {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (hTest : ∀ (u : Space Γ C → ℝ) {K : ℝ≥0},
      HasCompactSupport u → LipschitzWith K u →
      ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fun x => (u x : ℂ))) (planeInterior C) →
      k * V (fun x => (u x : ℂ)) ≤ domainWeakEnergy Γ C hI (fun x => (u x : ℂ))) :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∀ (_hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph E))
      (f : Space Γ C → ℝ) (hfL2 : MemLp f 2 μ) (gx gy : Plane → ℂ),
      WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (fun x => (f x : ℂ))) gx gy →
      domainGradientEnergy Γ C gx gy ≠ ⊤ →
      ∀ (v : OrbitSurface E → ℂ) (_hv : MemLp v 2 (OrbitSurface.area E)),
      weakEnergy E v < ⊤ →
      (∀ x : Space Γ C, v (ι x) = (f x : ℂ)) →
      k * V (fun x => (f x : ℂ)) ≤ domainGradientEnergy Γ C gx gy := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  exact finiteCut_real_weak_variance_of_smooth_double_extension Δ hf F hs hd z hz hk
    (fun u _ hc hLip hSmooth _ => hTest u hc hLip hSmooth)

end WP.Spectral.RelativeGeodesic
