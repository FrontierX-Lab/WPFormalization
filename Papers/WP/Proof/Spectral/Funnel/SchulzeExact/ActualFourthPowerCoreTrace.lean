import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPhysicalChartBump
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualFourthPowerChartWeight
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCoreAreaFromPhysicalLocalizers
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalCompactCoreTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalCompactTraceWindow

/-! The original compact part of the Green trace and its area use the
same finite fourth-power weights on the same hyperbolic surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff Topology ComplexConjugate
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel
open WP.V5.Spectral.ModelZeta

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

set_option maxHeartbeats 1600000 in
-- Both diagonal integrals use the same dependent Hilbert spaces as the original modes.
/-- A finite moving fourth-power partition of the actual core produces
its jointly continuous area and the analytic reduced Green trace. -/
theorem exists_actual_fourth_power_core_trace
    {ι : Type*} [Fintype ι] (T : Set ℝ≥0) (hT : IsCompact T) (w : ℝ) (hw : 1 < w)
    (hwRef : (w : ℂ) * (1 - (w : ℂ)) = -1)
    (core : ∀ s : T, ActualPDE.Surface (sourceGroup s) → ℝ)
    (c : ι → ℂ) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (hClosed : ∀ i, affinePhysicalSquare (c i) (δ i) '' (Icc 0 1 ×ˢ Icc 0 1) ⊆
      ActualPDE.upperHalfPlaneSet)
    (hInj : ∀ i (s : T), InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare (c i) (δ i)))
    (η : ι → ℂ → ℝ) (hη : ∀ i, ContDiff ℝ ∞ (η i)) (hηc : ∀ i, HasCompactSupport (η i))
    (hηI : ∀ i, tsupport (η i) ⊆ affinePhysicalSquare (c i) (δ i) '' (Ioo 0 1 ×ˢ Ioo 0 1))
    (V : ι → Set ℂ) (hV : ∀ i, IsOpen (V i)) (hVUpper : ∀ i, V i ⊆ ActualPDE.upperHalfPlaneSet)
    (hηV : ∀ i, tsupport (η i) ⊆ V i) (a : ι → T → ℂ → ℝ)
    (ha : ∀ i, ContinuousOn (uncurry (a i)) (univ ×ˢ V i))
    (g : ι → ∀ s : T, ActualPDE.Surface (sourceGroup s) → ℂ)
    (hg : ∀ i s, Continuous (g i s)) (hgK : ∀ i s, HasCompactSupport (g i s))
    (hOff : ∀ i (s : T), let q := OrbitSurface.projection (sourceGroup s) ∘ UpperHalfPlane.ofComplex
      ∀ x ∉ q '' physicalHalfOpenSquare (c i) (δ i), g i s x = 0)
    (hEval : ∀ i s z, z ∈ physicalHalfOpenSquare (c i) (δ i) →
      g i s (OrbitSurface.projection (sourceGroup s) (UpperHalfPlane.ofComplex z)) =
        ((η i z ^ 4 * a i s z : ℝ) : ℂ))
    (hPart : ∀ s q, (∑ i, g i s q) = ((core s q ^ 2 : ℝ) : ℂ))
    (u : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s)
    (hu : ∀ s : T, normalSourcePoleProjection literalNormalSourceFamily s = rankOne ℂ (u s) (u s)) :
    Continuous (fun s : T => ∫ x in OrbitSurface.fundamentalDomain (sourceGroup s),
      (core s (OrbitSurface.projection (sourceGroup s) x)) ^ 2) ∧
    ∃ C : T → ℂ → ℂ,
      (∀ s, AnalyticOnNhd ℂ (C s) (rightHalfPlane (1 / 2))) ∧
      Continuous (fun p : T × RightSpectralParameter => C p.1 p.2.val) ∧
      ∀ (s : T) (r : ℝ), 1 < r →
        let Γ := sourceGroup s
        let D := OrbitSurface.fundamentalDomain Γ
        let π := OrbitSurface.projection Γ
        let d := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
        let K := orbitRegularizedGreenDifferenceKernel Γ
          (originalInitialGreenDifferenceProfile r w d)
        let J (x : ℍ) := ((core s (π x) ^ 2 : ℝ) : ℂ) * K (π x) (π x)
        let m := ∫ x in D, core s (π x) ^ 2 * ‖u s (π x)‖ ^ 2
        let pole (v : ℝ) := ((modelEnergy s.val.val : ℂ) - (v : ℂ) * (1 - (v : ℂ)))⁻¹
        IntegrableOn J D ∧
          (∫ x in D, J x) = C s (r : ℂ) + (m : ℂ) * (pole r - pole w) := by
  let O (i : ι) := affinePhysicalSquare (c i) (δ i) '' (Ioo 0 1 ×ˢ Ioo 0 1)
  let e (i : ι) (z : ℂ) : ℂ := η i z
  have hO (i) : IsOpen (O i) := isOpen_actual_open_physical_square (c i) (δ i) (hδ i)
  have hOS (i) : O i ⊆ physicalHalfOpenSquare (c i) (δ i) :=
    image_mono (Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self)
  have hUpper (i) : physicalHalfOpenSquare (c i) (δ i) ⊆ ActualPDE.upperHalfPlaneSet :=
    (image_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans (hClosed i)
  have he (i) : ContDiff ℝ ∞ (e i) := Complex.ofRealCLM.contDiff.comp (hη i)
  have heEq (i) : tsupport (e i) = tsupport (η i) := by
    unfold tsupport
    congr 1
    ext z
    simp only [Function.mem_support,e,Complex.ofReal_ne_zero]
  have heC (i) : HasCompactSupport (e i) := by
    rw [HasCompactSupport,heEq]
    exact hηc i
  have heO (i) : tsupport (e i) ⊆ O i := by rw [heEq]; exact hηI i
  choose W ψ hW hψ hWψ hScale using fun i =>
    exists_actual_fourth_power_chart_weight (fun s : T => s.val) (c i) (δ i) (hδ i)
      (η i) (hη i).continuous (hηc i) (hηI i) (V i) (hV i) (hVUpper i) (hηV i)
      (a i) (ha i) (g i) (hEval i)
  refine ⟨continuous_actual_original_core_area_of_physical_localizers
    (fun s : T => s.val) core c δ hδ hUpper hInj e (fun i => (he i).continuous) heC
      W hW ψ hWψ g hg hgK hOff hScale hPart,?_⟩
  apply exists_actual_original_compact_core_trace T w hw core g hg hgK hPart u
  intro i
  let B := max 0 ((c i).im + δ i)
  have hHeight (z : ℂ) (hz : z ∈ physicalHalfOpenSquare (c i) (δ i)) : z.im ≤ B := by
    obtain ⟨⟨x,y⟩,⟨_,hy⟩,rfl⟩ := hz
    have hEq : (affinePhysicalSquare (c i) (δ i) (x,y)).im = (c i).im + δ i * y := by
      simp [affinePhysicalSquare]
    rw [hEq]
    exact (add_le_add (le_refl ((c i).im)) (mul_le_of_le_one_right (hδ i).le hy.2)).trans
      (le_max_right _ _)
  obtain ⟨M,M₀,hM₀,hM⟩ := exists_actual_square_smooth_cutoff_bounds (c i) (δ i)
    (fun z hz => hClosed i hz) (e i) (he i)
  exact exists_actual_original_weighted_compact_relative_trace T hT w hw hwRef (c i) (δ i)
    (hδ i) B M M₀ (le_max_left _ _) (O i) (hO i) (hOS i) (hUpper i) hHeight (hInj i)
    (e i) (he i) (heC i) (heO i) (heO i) hM₀ hM (W i) (hW i) (ψ i) (hψ i) (hWψ i)
    (g i) (fun s => (hg i s).measurable) (hOff i) (hScale i) u hu

end WP.V5.Spectral.SchulzeExact
