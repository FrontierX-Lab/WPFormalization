import Papers.WP.Proof.Geometry.ActualFermiNeumann.WeakCoordinateChangeAnalysis
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.CylinderH1TraceTarget
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space

/-! Periodic continuation of a convolution which agrees across the angular seam. -/

noncomputable section
set_option autoImplicit false

open Function MeasureTheory Set Filter
open scoped ContDiff Convolution Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def cylinderSmoothingRectangle (lo hi : ℝ) : Set Plane :=
  Ioo lo hi ×ˢ Icc (-1 : ℝ) 2

def cylinderSmoothingExtension (lo hi : ℝ) (f : Plane → ℂ) : Plane → ℂ :=
  (cylinderSmoothingRectangle lo hi).indicator f

def translatedCylinderCell (lo hi : ℝ) (n : ℤ) : Set Plane :=
  Ioo lo hi ×ˢ Icc (n : ℝ) (n + 1 : ℝ)

private theorem periodic_translation_measure {lo hi : ℝ} {f : Plane → ℂ}
    (hf : cylinderPeriodic f) (n : ℤ) :
    let A : Plane → Plane := fun p => p + (0, (-(n : ℝ)))
    MeasurePreserving A (volume.restrict (translatedCylinderCell lo hi n)) (cylinderMeasure lo hi) ∧
      f ∘ A = f := by
  have : (volume : Measure Plane).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let A : Plane → Plane := fun p => p + (0, (-(n : ℝ)))
  have hA : MeasurePreserving A volume volume := measurePreserving_add_right volume _
  have hEq : A ⁻¹' cylinderCell lo hi = translatedCylinderCell lo hi n := by
    ext p
    rcases p with ⟨r, θ⟩
    simp only [A, Set.mem_preimage, Prod.mk_add_mk, add_zero, cylinderCell,
      translatedCylinderCell, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro ⟨h, h₁, h₂⟩
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h₁, h₂⟩
      exact ⟨h, by linarith, by linarith⟩
  have hm : MeasurableSet (cylinderCell lo hi) := measurableSet_Ioo.prod measurableSet_Icc
  have hcell := hA.restrict_preimage hm
  have hperiod : f ∘ A = f := by
    funext p
    rcases p with ⟨r, θ⟩
    have ht : Function.Periodic (fun a : ℝ => f (r, a)) 1 := hf r
    simpa only [Function.comp_apply, A, Prod.mk_add_mk, add_zero, Int.cast_neg, mul_one]
      using ht.int_mul (-n) θ
  exact ⟨hEq ▸ hcell, hperiod⟩

theorem periodic_memLp_translatedCylinderCell {lo hi : ℝ} {f : Plane → ℂ}
    (hf : cylinderPeriodic f) (hL : MemLp f 2 (cylinderMeasure lo hi)) (n : ℤ) :
    MemLp f 2 (volume.restrict (translatedCylinderCell lo hi n)) := by
  obtain ⟨hA, hperiod⟩ := periodic_translation_measure (lo := lo) (hi := hi) hf n
  exact hperiod ▸ hL.comp_measurePreserving hA

theorem periodic_squared_integral_translatedCylinderCell {lo hi : ℝ} {f : Plane → ℂ}
    (hf : cylinderPeriodic f) (n : ℤ) :
    (∫ p, ‖f p‖ ^ 2 ∂volume.restrict (translatedCylinderCell lo hi n)) =
      ∫ p, ‖f p‖ ^ 2 ∂cylinderMeasure lo hi := by
  obtain ⟨hA, hperiod⟩ := periodic_translation_measure (lo := lo) (hi := hi) hf n
  let e := (Homeomorph.addRight ((0, -(n : ℝ)) : Plane)).toMeasurableEquiv
  have hA' : MeasurePreserving e (volume.restrict (translatedCylinderCell lo hi n))
      (cylinderMeasure lo hi) := hA
  have hEq (p : Plane) : f (e p) = f p := congrFun hperiod p
  simpa only [hEq] using hA'.integral_comp' (fun p => ‖f p‖ ^ 2)

set_option maxHeartbeats 1000000 in
theorem memLp_cylinderSmoothingExtension {lo hi : ℝ} {f : Plane → ℂ}
    (hf : cylinderPeriodic f) (hL : MemLp f 2 (cylinderMeasure lo hi)) :
    MemLp (cylinderSmoothingExtension lo hi f) 2 volume := by
  let K := cylinderSmoothingRectangle lo hi
  let μ (n : ℤ) := (volume : Measure Plane).restrict (translatedCylinderCell lo hi n)
  have hK : MeasurableSet K := measurableSet_Ioo.prod measurableSet_Icc
  apply (memLp_indicator_iff_restrict hK).mpr
  have hCover : K = (translatedCylinderCell lo hi (-1) ∪ translatedCylinderCell lo hi 0) ∪
      translatedCylinderCell lo hi 1 := by
    ext p
    rcases p with ⟨r, θ⟩
    simp only [K, cylinderSmoothingRectangle, translatedCylinderCell, Set.mem_prod,
      Set.mem_union, Set.mem_Icc, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_add_cancel,
      zero_add, one_add_one_eq_two]
    constructor
    · rintro ⟨hr, hlo, hhi⟩
      by_cases h0 : θ ≤ 0
      · exact Or.inl (Or.inl ⟨hr, hlo, h0⟩)
      by_cases h1 : θ ≤ 1
      · exact Or.inl (Or.inr ⟨hr, (lt_of_not_ge h0).le, h1⟩)
      exact Or.inr ⟨hr, (lt_of_not_ge h1).le, hhi⟩
    · rintro ((⟨hR, h₁, h₂⟩ | ⟨hR, h₁, h₂⟩) | ⟨hR, h₁, h₂⟩) <;>
        exact ⟨hR, by linarith, by linarith⟩
  have hdom : volume.restrict K ≤ μ (-1) + μ 0 + μ 1 := by
    rw [hCover]
    let S := translatedCylinderCell lo hi (-1) ∪ translatedCylinderCell lo hi 0
    have hLeft : volume.restrict S ≤ μ (-1) + μ 0 :=
      Measure.restrict_union_le (μ := (volume : Measure Plane)) _ _
    have hBoth : volume.restrict (S ∪ translatedCylinderCell lo hi 1) ≤ volume.restrict S + μ 1 :=
      Measure.restrict_union_le (μ := (volume : Measure Plane)) S _
    exact hBoth.trans (by simpa only [add_comm (μ 1)] using add_le_add_right hLeft (μ 1))
  have hm (n : ℤ) : MemLp f 2 (μ n) := periodic_memLp_translatedCylinderCell hf hL n
  have ha (n : ℤ) := (hm n).aestronglyMeasurable
  have hi (n : ℤ) := (memLp_two_iff_integrable_sq_norm (ha n)).mp (hm n)
  have hMeas := ((ha (-1)).add_measure (ha 0)).add_measure (ha 1)
  have hI := ((hi (-1)).add_measure (hi 0)).add_measure (hi 1)
  exact ((memLp_two_iff_integrable_sq_norm hMeas).mpr hI).mono_measure hdom

def periodizeCylinderSmoothing (f : Plane → ℂ) (p : Plane) : ℂ :=
  f (p.1, Int.fract p.2)

theorem periodizeCylinderSmoothing_periodic (f : Plane → ℂ) :
    cylinderPeriodic (periodizeCylinderSmoothing f) := by
  intro x θ
  simp only [periodizeCylinderSmoothing, Int.fract_add_one]

private theorem fract_eq_add_one {θ : ℝ} (h : θ ∈ Ico (-1 : ℝ) 0) :
    Int.fract θ = θ + 1 := by
  have hfloor : ⌊θ⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num; exact h)
  simp only [Int.fract, hfloor, Int.cast_neg, Int.cast_one, sub_neg_eq_add]

private theorem fract_eq_sub_one {θ : ℝ} (h : θ ∈ Ico (1 : ℝ) 2) :
    Int.fract θ = θ - 1 := by
  have hfloor : ⌊θ⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num; exact h)
  simp only [Int.fract, hfloor, Int.cast_one]

theorem periodizeCylinderSmoothing_eq {f : Plane → ℂ}
    (hseam : ∀ x θ : ℝ, θ ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) → f (x, θ + 1) = f (x, θ))
    (x θ : ℝ) (hθ : θ ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)) :
    periodizeCylinderSmoothing f (x, θ) = f (x, θ) := by
  change f (x, Int.fract θ) = f (x, θ)
  by_cases h0 : θ < 0
  · rw [fract_eq_add_one ⟨by linarith [hθ.1], h0⟩]
    exact hseam x θ ⟨hθ.1, by linarith⟩
  by_cases h1 : θ < 1
  · rw [Int.fract_eq_self.mpr ⟨le_of_not_gt h0, h1⟩]
  · rw [fract_eq_sub_one ⟨le_of_not_gt h1, by linarith [hθ.2]⟩]
    have hshift := hseam x (θ - 1) ⟨by linarith, by linarith [hθ.2]⟩
    simpa only [sub_add_cancel] using hshift.symm

theorem contDiff_periodizeCylinderSmoothing {n : ℕ∞} {f : Plane → ℂ}
    (hf : ContDiff ℝ n f)
    (hseam : ∀ x θ : ℝ, θ ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) → f (x, θ + 1) = f (x, θ)) :
    ContDiff ℝ n (periodizeCylinderSmoothing f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let j := ⌊p.2⌋
  let A : Plane → Plane := fun q => (q.1, q.2 - (j : ℝ))
  have hA : ContDiff ℝ n A := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  apply (hf.comp hA).contDiffAt.congr_of_eventuallyEq
  have hp : (A p).2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) := by
    change Int.fract p.2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)
    exact ⟨by linarith [Int.fract_nonneg p.2], by linarith [Int.fract_lt_one p.2]⟩
  have hq : ∀ᶠ q in 𝓝 p, (A q).2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) :=
    (continuous_snd.comp hA.continuous).continuousAt.eventually
      (isOpen_Ioo.mem_nhds hp)
  filter_upwards [hq] with q hq
  have hE := periodizeCylinderSmoothing_eq hseam q.1 (q.2 - (j : ℝ)) hq
  simpa only [periodizeCylinderSmoothing, Int.fract_sub_intCast, Function.comp_apply, A] using hE

theorem cylinderSmoothingExtension_seam {lo hi : ℝ} {f : Plane → ℂ} {k : Plane → ℝ}
    (hf : cylinderPeriodic f) (hk : support k ⊆ Metric.ball 0 (1 / 4 : ℝ)) :
    ∀ x θ : ℝ, θ ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) →
      kernelSmooth k (cylinderSmoothingExtension lo hi f) (x, θ + 1) =
        kernelSmooth k (cylinderSmoothingExtension lo hi f) (x, θ) := by
  intro x θ hθ
  change (∫ p : Plane, k p • cylinderSmoothingExtension lo hi f ((x, θ + 1) - p)) =
    ∫ p : Plane, k p • cylinderSmoothingExtension lo hi f ((x, θ) - p)
  apply integral_congr_ae
  filter_upwards with p
  by_cases hpk : k p = 0
  · simp [hpk]
  have hpn : ‖p‖ < (1 / 4 : ℝ) := by simpa using hk hpk
  have hpθ : |p.2| < (1 / 4 : ℝ) := lt_of_le_of_lt (norm_snd_le p) hpn
  obtain ⟨hpL, hpR⟩ := abs_lt.mp hpθ
  have hleft : θ - p.2 ∈ Icc (-1 : ℝ) 2 := by
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hright : θ + 1 - p.2 ∈ Icc (-1 : ℝ) 2 := by
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  change k p • cylinderSmoothingExtension lo hi f (x - p.1, θ + 1 - p.2) =
    k p • cylinderSmoothingExtension lo hi f (x - p.1, θ - p.2)
  unfold cylinderSmoothingExtension
  by_cases hx : x - p.1 ∈ Ioo lo hi
  · rw [indicator_of_mem (show
        (x - p.1, θ + 1 - p.2) ∈ cylinderSmoothingRectangle lo hi from ⟨hx, hright⟩),
      indicator_of_mem (show
        (x - p.1, θ - p.2) ∈ cylinderSmoothingRectangle lo hi from ⟨hx, hleft⟩),
      show θ + 1 - p.2 = θ - p.2 + 1 by ring, hf]
  · have hleft' : (x - p.1, θ - p.2) ∉ cylinderSmoothingRectangle lo hi := fun h => hx h.1
    have hright' : (x - p.1, θ + 1 - p.2) ∉ cylinderSmoothingRectangle lo hi := fun h => hx h.1
    rw [indicator_of_notMem hright', indicator_of_notMem hleft']

end WP.V5.Stage1.FermiCollar
