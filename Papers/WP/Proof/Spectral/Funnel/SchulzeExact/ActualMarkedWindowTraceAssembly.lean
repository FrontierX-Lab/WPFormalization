import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPhysicalLocalTraceAssembly
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveMarkedEndReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalGreenSoftWeights
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualRelativeTraceNeighborhoods

/-! The original compact and end trace formulas recombine in one
parameter window, with the literal complement and the same pole. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.ModelZeta WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane NNReal BigOperators Topology

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- The regularized actual diagonal at real initial Euler values. -/
def actualGreenInitialRelativeDiagonal (s : ℝ≥0) (r w : ℝ) (x : ℍ) : ℂ :=
  let Γ := sourceGroup s
  let q := OrbitSurface.projection Γ x
  orbitRegularizedGreenDifferenceKernel Γ
    (originalInitialGreenDifferenceProfile r w
      (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))) q q

/-- Resolvent scalar of the genuine original eigenmode. -/
def actualGreenInitialPoleValue (s : ℝ≥0) (r : ℝ) : ℂ :=
  ((modelEnergy s.val : ℂ) - (r : ℂ) * (1 - (r : ℂ)))⁻¹

/-- The measured mass of the actual normalized small mode in one
localization weight. -/
def actualGreenObservedModeMass (s : ℝ≥0) (J : OrbitSurface (sourceGroup s) → ℝ)
    (u : normalSourceHilbert literalNormalSourceFamily s) : ℝ :=
  ∫ x in OrbitSurface.fundamentalDomain (sourceGroup s),
    J (OrbitSurface.projection (sourceGroup s) x) ^ 2 *
      ‖u (OrbitSurface.projection (sourceGroup s) x)‖ ^ 2

/-- In a common physical window, the actual compact trace and the three
actual end traces, evaluated on the same modes and the same cutouts,
determine the open local regular Green trace. -/
theorem exists_actual_marked_window_relative_trace
    (s₀ : ℝ≥0) (T : Set ℝ≥0) (hT : T ∈ 𝓝 s₀) (w : ℝ) (hw : 1 < w)
    (A B e m : ℝ) (hB : 0 < B) (hBA : B < A) (he : 0 < e) (hem : e < m)
    (V : T → Set ℍ) (core : ∀ s : T, OrbitSurface (sourceGroup s) → ℝ)
    (ends : ∀ s : T, Fin 3 → OrbitSurface (sourceGroup s) → ℝ)
    (hCore : ∀ s, Continuous (core s)) (hEnds : ∀ s j, Continuous (ends s j))
    (hSq : ∀ s q, core s q ^ 2 + ∑ j, ends s j q ^ 2 = 1)
    (hCArea : Continuous (fun s : T => ∫ x in OrbitSurface.fundamentalDomain (sourceGroup s),
      (core s (OrbitSurface.projection (sourceGroup s) x)) ^ 2))
    (u : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s) (hu : ∀ s, ‖u s‖ = 1)
    (C : T → ℂ → ℂ) (E : Fin 3 → T → ℂ → ℂ)
    (hCA : ∀ s, AnalyticOnNhd ℂ (C s) (rightHalfPlane (1 / 2)))
    (hEA : ∀ j s, AnalyticOnNhd ℂ (E j s) (rightHalfPlane (1 / 2)))
    (hCC : Continuous (fun p : T × rightHalfPlane (1 / 2) => C p.1 p.2.val))
    (hEC : ∀ j, Continuous (fun p : T × rightHalfPlane (1 / 2) => E j p.1 p.2.val))
    (hInitGeom : ∀ (s : T) (r : ℝ), 1 < r → ∃ comp : Fin 3 → ℝ,
      OriginalPhysicalGreenInitialTraceReadout literalNormalSourceFamily s r w
        (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)) (core s)
        (actualPositiveGreenMarkedDiagonal s.val (V s) (ends s) r w) comp ∧
      let Z := unitCuspGreenComplementWeight (uniformHeight m) (uniformHeight e)
      let W := signedAreaGreenComplementWeight (-A) (-B)
      (∑ j, comp j) = (physicalTotalCyclicGreenTail s.val B (uniformHeight e)⁻¹ W Z (r : ℂ) -
        physicalTotalCyclicGreenTail s.val B (uniformHeight e)⁻¹ W Z (w : ℂ)).re)
    (hInitCore : ∀ (s : T) (r : ℝ), 1 < r →
      let Γ := sourceGroup s
      let π := OrbitSurface.projection Γ
      let D := OrbitSurface.fundamentalDomain Γ
      let G (x : ℍ) := ((core s (π x) ^ 2 : ℝ) : ℂ) *
        actualGreenInitialRelativeDiagonal s.val r w x
      IntegrableOn G D ∧ ∫ x in D,G x =
        C s (r : ℂ) + (actualGreenObservedModeMass s.val (core s) (u s) : ℂ) *
          (actualGreenInitialPoleValue s.val r - actualGreenInitialPoleValue s.val w))
    (hInitEnd : ∀ (j : Fin 3) (s : T) (r : ℝ), 1 < r →
      let Γ := sourceGroup s
      let π := OrbitSurface.projection Γ
      let D := OrbitSurface.fundamentalDomain Γ
      let G (x : ℍ) := ((ends s j (π x) ^ 2 : ℝ) : ℂ) *
        actualGreenInitialRelativeDiagonal s.val r w x -
        actualPositiveGreenMarkedDiagonal s.val (V s) (ends s) r w j x
      IntegrableOn G D ∧ ∫ x in D,G x =
        E j s (r : ℂ) + (actualGreenObservedModeMass s.val (ends s j) (u s) : ℂ) *
          (actualGreenInitialPoleValue s.val r - actualGreenInitialPoleValue s.val w)) :
    ∃ U : Set ℝ≥0, IsOpen U ∧ s₀ ∈ U ∧ ∃ R : U → ℂ → ℂ,
      (∀ s, AnalyticOnNhd ℂ (R s) (rightHalfPlane (1 / 2))) ∧
      Continuous (fun p : U × rightHalfPlane (1 / 2) => R p.1 p.2.val) ∧
      ∀ (s : U) (r : ℝ), 1 < r → R s (r : ℂ) =
        actualInitialGreenRegularLogTrace literalNormalSourceFamily s.val r / (2 * (r : ℂ) - 1) -
          actualInitialGreenRegularLogTrace literalNormalSourceFamily s.val w /
            (2 * (w : ℂ) - 1) := by
  have hHeight : 0 < uniformHeight e := by unfold uniformHeight; positivity
  have hHeights : uniformHeight m < uniformHeight e := by
    unfold uniformHeight
    exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
      (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hem) (by norm_num))
  obtain ⟨hWC,hWB,_⟩ := signed_area_green_complement_weight (-A) (-B) (neg_lt_neg hBA)
  obtain ⟨hZC,hZB,_⟩ := unit_cusp_green_complement_weight (uniformHeight m) (uniformHeight e)
    hHeight hHeights
  obtain ⟨R,hRA,hRC,hRead⟩ := exists_actual_physical_local_relative_trace_of_partition T w hw
    B (uniformHeight e)⁻¹ hB (inv_pos.mpr hHeight) _ _ hWC hZC hWB hZB core
    (fun j s => ends s j) (fun s => (hCore s).measurable) (fun j s => (hEnds s j).measurable)
    hSq hCArea u hu C E hCA hEA hCC hEC (by
      intro s r hr
      obtain ⟨comp,hGeom,hComp⟩ := hInitGeom s r hr
      exact ⟨actualPositiveGreenMarkedDiagonal s.val (V s) (ends s) r w,comp,
        hGeom,hComp,(hInitCore s r hr).1,fun j => (hInitEnd j s r hr).1,
        (hInitCore s r hr).2,fun j => (hInitEnd j s r hr).2⟩)
  exact exists_open_actual_relative_trace_of_window literalNormalSourceFamily s₀ w T hT
    R hRA hRC hRead

end WP.V5.Spectral.SchulzeExact
