import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.DarbouxPointwise
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalCore
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Mathlib.Analysis.Calculus.Deriv.Star


noncomputable section
set_option autoImplicit false

open Set Metric Filter MeasureTheory
open scoped _root_.Topology

namespace WP.V5.AmbientSpectral

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure X} [IsLocallyFiniteMeasure μ]

private theorem integrable_compact_timeSlice {K : Set X} (hK : IsCompact K)
    {U : Set ℝ} {F : ℝ → X → E}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ K)) {t : ℝ} (ht : t ∈ U) :
    IntegrableOn (F t) K μ :=
  (hF.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨ht, hx⟩)).integrableOn_compact hK

/-- Joint continuity gives continuity of its time slice integrated over
one compact support, with a bound on each compact time neighborhood. -/
theorem continuous_compact_timeIntegral {K : Set X} (hK : IsCompact K) (hKm : MeasurableSet K)
    (F : ℝ → X → E) (hF : Continuous (Function.uncurry F)) :
    Continuous (fun s => ∫ x in K, F s x ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let ν := μ.restrict K
  obtain ⟨B, hB⟩ := ((isCompact_closedBall t (1 : ℝ)).prod hK).exists_bound_of_continuousOn
    hF.continuousOn
  refine continuousAt_of_dominated (μ := ν) (bound := fun _ => B)
    (Eventually.of_forall fun s => ?_) ?_ (integrableOn_const hK.measure_lt_top.ne) ?_
  · exact (integrable_compact_timeSlice hK hF.continuousOn (mem_univ s)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds t zero_lt_one] with s hs
    filter_upwards [ae_restrict_mem hKm] with x hx
    exact hB (s, x) ⟨ball_subset_closedBall hs, hx⟩
  · exact ae_of_all _ fun x => (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Differentiation against the original area on a compact point support.
The jointly continuous derivative has a uniform bound on a compact time
neighborhood and the same compact point support. -/
theorem hasDerivAt_compact_timeIntegral {K : Set X} (hK : IsCompact K) (hKm : MeasurableSet K)
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (F D : ℝ → X → E)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ K))
    (hD : ContinuousOn (Function.uncurry D) (U ×ˢ K))
    (hDeriv : ∀ s ∈ U, ∀ x ∈ K, HasDerivAt (F · x) (D s x) s) :
    HasDerivAt (fun s => ∫ x in K, F s x ∂μ) (∫ x in K, D t x ∂μ) t := by
  let ν := μ.restrict K
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ht)
  have hClosed : closedBall t (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hb
  have hCont : ContinuousOn (Function.uncurry D) (closedBall t (r / 2) ×ˢ K) :=
    hD.mono (Set.prod_mono hClosed Subset.rfl)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t (r / 2)).prod hK).exists_bound_of_continuousOn hCont
  have hMeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) ν := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact (integrable_compact_timeSlice (μ := μ) hK hF hs).aestronglyMeasurable
  have hBound : ∀ᵐ x ∂ν, ∀ s ∈ ball t (r / 2), ‖D s x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hKm] with x hx
    exact fun s hs => hM (s, x) ⟨ball_subset_closedBall hs, hx⟩
  have hDiff : ∀ᵐ x ∂ν, ∀ s ∈ ball t (r / 2), HasDerivAt (F · x) (D s x) s := by
    filter_upwards [ae_restrict_mem hKm] with x hx
    exact fun s hs => hDeriv s (hClosed (ball_subset_closedBall hs)) x hx
  have hConst : Integrable (fun _ : X => M) ν := integrableOn_const hK.measure_lt_top.ne
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t (half_pos hr))
    hMeas (integrable_compact_timeSlice hK hF ht)
    (integrable_compact_timeSlice hK hD ht).aestronglyMeasurable hBound hConst hDiff).2

/-- Integrating the pointwise divergence-form equation over the original
compact tests preserves the time equation and its sign. -/
theorem compact_timeIntegral_darboux {K : Set X} (hK : IsCompact K) (hKm : MeasurableSet K)
    (F D L : ℝ → X → E)
    (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ K))
    (hD : ContinuousOn (Function.uncurry D) (Ioi 0 ×ˢ K))
    (hL : ContinuousOn (Function.uncurry L) (Ioi 0 ×ˢ K))
    (hF' : ∀ s > 0, ∀ x ∈ K, HasDerivAt (F · x) (D s x) s)
    (hD' : ∀ s > 0, ∀ x ∈ K, HasDerivAt (fun r => Real.sinh r • D r x)
        ((-Real.sinh s) • L s x) s)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => Real.sinh s • deriv (fun r => ∫ x in K, F r x ∂μ) s)
      ((-Real.sinh t) • (∫ x in K, L t x ∂μ)) t := by
  let G (s : ℝ) (x : X) := Real.sinh s • D s x
  let G' (s : ℝ) (x : X) := (-Real.sinh s) • L s x
  have hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ K) :=
    (Real.continuous_sinh.comp continuous_fst).continuousOn.smul hD
  have hG' : ContinuousOn (Function.uncurry G') (Ioi 0 ×ˢ K) :=
    (Real.continuous_sinh.comp continuous_fst).neg.continuousOn.smul hL
  have hDarboux := hasDerivAt_compact_timeIntegral (μ := μ) hK hKm isOpen_Ioi ht G G' hG hG' hD'
  have hEq (s : ℝ) (hs : 0 < s) : deriv (fun r => ∫ x in K, F r x ∂μ) s = ∫ x in K, D s x ∂μ :=
    (hasDerivAt_compact_timeIntegral (μ := μ) hK hKm isOpen_Ioi hs F D hF hD hF').deriv
  have hNearby : (fun s => ∫ x in K, G s x ∂μ) =ᶠ[𝓝 t]
      (fun s => Real.sinh s • deriv (fun r => ∫ x in K, F r x ∂μ) s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp only [G, integral_smul, hEq s hs]
  convert hDarboux.congr_of_eventuallyEq hNearby.symm using 1
  exact (integral_smul (-Real.sinh t) (L t)).symm

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups InnerProductSpace Topology
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.ActualOperator

namespace WP.V5.AmbientSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "L2" => ActualPDE.L2Space Γ
local notation "Core" => compactCoreGraph Γ

/-- The weak time equation and symmetry imply that the spherical mean
commutes with the literal positive Laplacian on its original compact core.
This only uses Green's identity on that same core. -/
theorem darboux_core_commutes (T : ℝ → L2 →L[ℂ] L2)
    (hSymm : ∀ t (x y : L2), inner ℂ x (T t y) = inner ℂ (T t x) y)
    (hRaw : ∀ t (y : L2 × L2), y ∈ Core → ∃ d, (T t y.1, d) ∈ Core)
    (hDarboux : ∀ x y : L2 × L2, x ∈ Core → y ∈ Core → ∀ t > 0,
      HasDerivAt
        (fun s => Real.sinh s • deriv (fun r => inner ℂ x.1 (T r y.1)) s)
        ((-Real.sinh t) • inner ℂ x.1 (T t y.2)) t)
    {t : ℝ} (ht : 0 < t) (y : L2 × L2) (hy : y ∈ Core) :
    (T t y.1, T t y.2) ∈ Core := by
  obtain ⟨d, hd⟩ := hRaw t y hy
  have hCoefficient (x : L2 × L2) (hx : x ∈ Core) :
      inner ℂ x.1 (T t y.2) = inner ℂ x.2 (T t y.1) := by
    have hRev : (fun r => inner ℂ x.1 (T r y.1)) =
        fun r => star (inner ℂ y.1 (T r x.1)) := by
      funext r
      rw [hSymm]
      exact (inner_conj_symm (T r x.1) y.1).symm
    have h1 := hDarboux x y hx hy t ht
    have h2 := (hDarboux y x hy hx t ht).star
    rw [hRev] at h1
    simp only [deriv.star'] at h1
    have h2' : HasDerivAt
        (fun s => Real.sinh s • star (deriv (fun r => inner ℂ y.1 (T r x.1)) s))
        ((-Real.sinh t) • inner ℂ x.2 (T t y.1)) t := by
      have hStar : star (inner ℂ y.1 (T t x.2)) = inner ℂ x.2 (T t y.1) := by
        rw [hSymm]
        exact inner_conj_symm _ _
      simpa only [star_smul, star_trivial, hStar] using h2
    have hRes := h1.unique h2'
    have hne : -Real.sinh t ≠ 0 := neg_ne_zero.mpr (Real.sinh_pos_iff.mpr ht).ne'
    have hCancel := congrArg (fun w : ℂ => (-Real.sinh t)⁻¹ • w) hRes
    simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using hCancel
  have hTest (x : L2 × L2) (hx : x ∈ Core) : inner ℂ x.1 d = inner ℂ x.1 (T t y.2) := by
    exact (compactCoreGraph_green_symmetry Γ x (T t y.1, d) hx hd).symm.trans
      (hCoefficient x hx).symm
  have hClosed : IsClosed {u : L2 | inner ℂ u d = inner ℂ u (T t y.2)} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hSubset : ((compactCoreGraph Γ).map (LinearMap.fst ℂ L2 L2) : Set L2) ⊆
      {u : L2 | inner ℂ u d = inner ℂ u (T t y.2)} := by
    intro u hu
    obtain ⟨x, hx, hXu⟩ := Submodule.mem_map.mp hu
    change x.1 = u at hXu
    exact hXu ▸ hTest x hx
  have hEqual : d = T t y.2 := by
    apply ext_inner_left ℂ
    intro u
    exact closure_minimal hSubset hClosed (compactCoreGraph_dense Γ u)
  exact hEqual ▸ hd

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff _root_.Topology InnerProductSpace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Stage1.MarkedQuotientTransport
open WP.Geometry.HyperbolicModel

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "qArea" => ActualPDE.surfaceArea l.group
local notation "L2" => ActualPDE.L2Space l.group
local notation "Core" => compactCoreGraph l.group
local notation "T" => originalNativeSphericalAverage Γ l
local notation "M" => originalNativeAngularMean Γ l

private theorem originalAngularMean_memLp (u : Q → ℂ) (hc : Continuous u)
    (hC : HasCompactSupport u) (b : ℝ) (hb : ∀ p, ‖u p‖ ≤ b) (s : ℝ) :
    MemLp (M s u) 2 qArea := by
  have hSection : Continuous (fun p : Q => (s, p)) := continuous_const.prodMk continuous_id
  have hCont := (originalNativeAngularMean_continuous_joint Γ l u hc b hb).comp hSection
  have hSlice : (fun p : ℝ × Q => M p.1 u p.2) ∘ (fun p : Q => (s, p)) = M s u := rfl
  rw [hSlice] at hCont
  have hSupp : HasCompactSupport (M s u) := originalNativeAngularMean_hasCompactSupport Γ l s u hC
  exact hCont.memLp_of_hasCompactSupport (μ := qArea) hSupp

private theorem inner_toLp_on_test_support (a r : Q → ℂ)
    (ha : MemLp a 2 qArea) (hr : MemLp r 2 qArea) :
    inner ℂ (ha.toLp a) (hr.toLp r) = ∫ p in tsupport a, inner ℂ (a p) (r p) ∂qArea := by
  have hMeas : MeasurableSet (tsupport a) := isClosed_closure.measurableSet
  rw [L2.inner_def, ← integral_indicator hMeas]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hr.coeFn_toLp] with p hp hq
  rw [hp, hq]
  by_cases hSupp : p ∈ tsupport a
  · rw [indicator_of_mem hSupp]
  · rw [indicator_of_notMem hSupp, image_eq_zero_of_notMem_tsupport hSupp, inner_zero_left]

/-- The physical spherical averages satisfy the exact weak time equation
on the original two components of the smooth compact differential graph. -/
theorem originalNativeSphericalAverage_weak_darboux_path (x y : L2 × L2)
    (hx : x ∈ Core) (hy : y ∈ Core) :
    let q := fun s : ℝ => inner ℂ x.1 (T s y.1)
    Continuous (deriv q) ∧ (∀ s, HasDerivAt q (deriv q s) s) ∧
      ∀ t > 0, HasDerivAt (fun s => Real.sinh s • deriv q s)
        ((-Real.sinh t) • inner ℂ x.1 (T t y.2)) t := by
  intro q
  obtain ⟨a, _, ha, _, haC, _, ha1, _⟩ :=
    (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff l.group x).mp hx
  obtain ⟨u, v, hu, hv, huC, huLap, hu1, hv2⟩ :=
    (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff l.group y).mp hy
  obtain ⟨v', hvC', hvSupp', _, hvLap'⟩ := exists_actual_compact_laplacian l.group u hu.1 huC
  have hvEq : v' = v := by
    funext p
    obtain ⟨w, rfl⟩ := OrbitSurface.projection_surjective l.group p
    exact (hvLap' w).symm.trans (huLap w)
  have hvC : Continuous v := hvEq ▸ hvC'
  have hvSupp : HasCompactSupport v := hvEq ▸ hvSupp'
  have haCont := continuous_of_native_smooth Γ l a ha.1
  have huCont := continuous_of_native_smooth Γ l u hu.1
  obtain ⟨A, hA⟩ := bounded_of_continuous_compact Γ l u huCont huC
  obtain ⟨B, hB⟩ := bounded_of_continuous_compact Γ l v hvC hvSupp
  let K := tsupport a
  let F (s : ℝ) (p : Q) := inner ℂ (a p) (M s u p)
  let D (s : ℝ) (p : Q) := inner ℂ (a p) (deriv (fun r => M r u p) s)
  let V (s : ℝ) (p : Q) := inner ℂ (a p) (M s v p)
  have hua := originalNativeAngularMean_continuous_time_deriv Γ l u hu.1
  have hF : Continuous (Function.uncurry F) := (haCont.comp continuous_snd).inner hua.1
  have hD : Continuous (Function.uncurry D) := (haCont.comp continuous_snd).inner hua.2
  have hV : Continuous (Function.uncurry V) := (haCont.comp continuous_snd).inner
    (originalNativeAngularMean_continuous_joint Γ l v hvC B hB)
  have hDerivative (s : ℝ) (p : Q) (_ : p ∈ K) :
      HasDerivAt (F · p) (D s p) s := by
    have hS : DifferentiableAt ℝ (fun r => M r u p) s := by
      obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective l.group p
      have hW := originalNativeAngularMean_contDiffOn Γ l u hu.1
      have hOpen : IsOpen (univ ×ˢ ActualPDE.upperHalfPlaneSet : Set (ℝ × ℂ)) :=
        isOpen_univ.prod (isOpen_lt continuous_const Complex.continuous_im)
      have hp : (s, (z : ℂ)) ∈ (univ ×ˢ ActualPDE.upperHalfPlaneSet : Set (ℝ × ℂ)) :=
        ⟨mem_univ _, z.im_pos⟩
      have hAt := ((hW _ hp).contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by simp)
      have hCoord : DifferentiableAt ℝ (fun r : ℝ => (r, (z : ℂ))) s :=
        differentiableAt_id.prodMk (differentiableAt_const (z : ℂ))
      have hComp := hAt.comp s hCoord
      change DifferentiableAt ℝ (fun r => ActualPDE.zeroExtendedLift l.group (M r u) (z : ℂ)) s at hComp
      simpa only [ActualPDE.zeroExtendedLift, show 0 < (z : ℂ).im from z.im_pos, dite_eq_left]
        using hComp
    let L := (innerSL ℂ (a p)).restrictScalars ℝ
    change HasDerivAt (fun r => L (M r u p)) (L (deriv (fun r => M r u p) s)) s
    exact L.hasFDerivAt.comp_hasDerivAt s hS.hasDerivAt
  have hFlux (s : ℝ) (hs : 0 < s) (p : Q) (_ : p ∈ K) :
      HasDerivAt (fun r => Real.sinh r • D r p) ((-Real.sinh s) • V s p) s := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective l.group p
    have hPoint := originalNativeAngularMean_darboux Γ l u v hu.1 hvC huLap z hs
    let L := (innerSL ℂ (a (OrbitSurface.projection l.group z))).restrictScalars ℝ
    let F₁ (r : ℝ) := deriv (fun q => M q u (OrbitSurface.projection l.group z)) r
    let V₁ := M s v (OrbitSurface.projection l.group z)
    have hComp := L.hasFDerivAt.comp_hasDerivAt s hPoint
    change HasDerivAt (fun r => L (Real.sinh r • F₁ r)) (L ((-Real.sinh s) • V₁)) s at hComp
    simp only [map_smul] at hComp
    exact hComp
  have hCoeff (s : ℝ) : q s = ∫ p in K, F s p ∂qArea := by
    change inner ℂ x.1 (T s y.1) = _
    have hMem := originalAngularMean_memLp Γ l u huCont huC A hA s
    have hAeq := originalNativeSphericalAverage_toLp Γ l s u huCont A hA hu.2 hMem
    rw [← ha1, ← hu1, hAeq]
    exact inner_toLp_on_test_support Γ l a (M s u) ha.2 hMem
  have hSecond (t : ℝ) : inner ℂ x.1 (T t y.2) = ∫ p in K, V t p ∂qArea := by
    have hMem := originalAngularMean_memLp Γ l v hvC hvSupp B hB t
    have hAeq := originalNativeSphericalAverage_toLp Γ l t v hvC B hB hv hMem
    rw [← ha1, ← hv2, hAeq]
    exact inner_toLp_on_test_support Γ l a (M t v) ha.2 hMem
  have hCoeffFun : q = fun s => ∫ p in K, F s p ∂qArea := funext hCoeff
  have hHas (s : ℝ) : HasDerivAt q (∫ p in K, D s p ∂qArea) s := by
    rw [hCoeffFun]
    exact hasDerivAt_compact_timeIntegral (μ := qArea) haC isClosed_closure.measurableSet
      isOpen_univ (mem_univ s) F D hF.continuousOn hD.continuousOn
      (fun s _ p hp => hDerivative s p hp)
  have hDq : deriv q = fun s => ∫ p in K, D s p ∂qArea := funext fun s => (hHas s).deriv
  refine ⟨?_, fun s => ?_, fun t ht => ?_⟩
  · rw [hDq]
    exact continuous_compact_timeIntegral (μ := qArea) haC isClosed_closure.measurableSet D hD
  · rw [hDq]
    exact hHas s
  · have hWeak := compact_timeIntegral_darboux (μ := qArea) haC isClosed_closure.measurableSet F D V
      hF.continuousOn hD.continuousOn hV.continuousOn (fun s _ p hp => hDerivative s p hp) hFlux ht
    simpa only [hCoeffFun, hSecond] using hWeak

/-- The divergence identity on the same two physical core vectors. -/
theorem originalNativeSphericalAverage_weak_darboux (x y : L2 × L2)
    (hx : x ∈ Core) (hy : y ∈ Core) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => Real.sinh s • deriv (fun r => inner ℂ x.1 (T r y.1)) s)
      ((-Real.sinh t) • inner ℂ x.1 (T t y.2)) t :=
  (originalNativeSphericalAverage_weak_darboux_path Γ l x y hx hy).2.2 t ht

/-- The true geometric spherical mean commutes with the original compact
positive differential graph at positive times. -/
theorem originalNativeSphericalAverage_core_commutes {t : ℝ} (ht : 0 < t)
    (y : L2 × L2) (hy : y ∈ Core) : (T t y.1, T t y.2) ∈ Core :=
  darboux_core_commutes l.group T (originalNativeSphericalAverage_inner_rev Γ l)
    (originalNativeSphericalAverage_core_domain Γ l)
    (fun x y hx hy _ ht => originalNativeSphericalAverage_weak_darboux Γ l x y hx hy ht) ht y hy

end WP.V5.AmbientSpectral
