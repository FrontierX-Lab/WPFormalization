module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Ring

/-! Real-plane integration by parts with one compactly supported test. -/

public section

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace WP.Analysis.CompactMinmax

private def derivative (v : ℂ) (f : ℂ → ℝ) (x : ℂ) : ℝ := fderiv ℝ f x v

private theorem derivative_smooth (v : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (derivative v f) :=
  (hf.contDiff_fderiv_apply (by simp [ENat.coe_top_add_one])).comp
    (contDiff_id.prodMk contDiff_const)

private theorem euclidean_green_global {f g : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport f) :
    (∫ x, f x * -(derivative 1 (derivative 1 g) x +
      derivative Complex.I (derivative Complex.I g) x)) =
      ∫ x, derivative 1 f x * derivative 1 g x +
        derivative Complex.I f x * derivative Complex.I g x := by
  have h₁ (v : ℂ) : Integrable (fun x ↦ f x * derivative v (derivative v g) x) :=
    Continuous.integrable_of_hasCompactSupport
      (hf.continuous.mul (derivative_smooth v (derivative_smooth v hg)).continuous) hc.mul_right
  have h₂ (v : ℂ) : Integrable (fun x ↦ derivative v f x * derivative v g x) :=
    Continuous.integrable_of_hasCompactSupport
      ((derivative_smooth v hf).continuous.mul (derivative_smooth v hg).continuous)
      (hc.fderiv_apply ℝ v).mul_right
  have hPair (v : ℂ) : (∫ x, f x * derivative v (derivative v g) x) =
      -(∫ x, derivative v f x * derivative v g x) := by
    have h₀ : Integrable (fun x ↦ f x * derivative v g x) :=
      (hf.continuous.mul (derivative_smooth v hg).continuous).integrable_of_hasCompactSupport
        hc.mul_right
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h₂ v) (h₁ v) h₀
      (fun x _ ↦ hf.differentiable (by simp) x)
      (fun x _ ↦ (derivative_smooth v hg).differentiable (by simp) x)
  simp_rw [mul_neg, mul_add]
  rw [integral_neg, integral_add (h₁ 1) (h₁ Complex.I), hPair 1, hPair Complex.I,
    integral_add (h₂ 1) (h₂ Complex.I)]
  ring

/-- The real two-dimensional Green formula for the literal real coordinate
derivatives, with one compact test supported inside its smooth chart. -/
theorem euclidean_green_real_local {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiffOn ℝ ∞ g U) (hc : HasCompactSupport f)
    (hcf : tsupport f ⊆ U) :
    (∫ x, f x * -(fderiv ℝ (fun p ↦ fderiv ℝ g p 1) x 1 +
      fderiv ℝ (fun p ↦ fderiv ℝ g p Complex.I) x Complex.I)) =
      ∫ x, fderiv ℝ f x 1 * fderiv ℝ g x 1 + fderiv ℝ f x Complex.I * fderiv ℝ g x Complex.I := by
  obtain ⟨S, hS, hKS, hSU⟩ := hc.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hcf)
  -- The ambient compact set is the support of the test. Shrink a second
  -- neighborhood around it so that the cutoff is one on a whole neighborhood.
  obtain ⟨V, hV, hKV, hVS⟩ := hc.exists_isOpen_closure_subset (hS.mem_nhdsSet.mpr hKS)
  obtain ⟨η, hη, _, hηS, hηOne⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    hS isClosed_closure hVS
  let G := fun z ↦ η z * g z
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact hη.contDiffAt.mul ((hg z hz).contDiffAt (hU.mem_nhds hz))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun h ↦ hz (hSU h))] with x hx
      have hη0 : η x = 0 := by
        by_contra hηne
        exact hx (subset_closure (hηS ▸ (show x ∈ Function.support η from hηne)))
      simp [G, hη0]
  have hEq (z : ℂ) (hz : z ∈ tsupport f) : G =ᶠ[𝓝 z] g := by
    filter_upwards [hV.mem_nhds (hKV hz)] with x hx
    simp [G, (hηOne x).mp (subset_closure hx)]
  have hFirst (z : ℂ) (hz : z ∈ tsupport f) (v : ℂ) : derivative v G z = derivative v g z := by
    simp only [derivative, (hEq z hz).fderiv_eq]
  have hSecond (z : ℂ) (hz : z ∈ tsupport f) (v : ℂ) :
      derivative v (derivative v G) z = derivative v (derivative v g) z := by
    have he : derivative v G =ᶠ[𝓝 z] derivative v g := by
      filter_upwards [(hEq z hz).eventuallyEq_nhds] with x hx
      simp only [derivative, hx.fderiv_eq]
    simp only [derivative, he.fderiv_eq]
  have hZero (z : ℂ) (hz : z ∉ tsupport f) : f z = 0 ∧ fderiv ℝ f z = 0 := by
    have h : f =ᶠ[𝓝 z] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    exact ⟨h.eq_of_nhds,
      h.fderiv_eq.trans (congrFun (fderiv_fun_const (𝕜 := ℝ) (E := ℂ) (0 : ℝ)) z)⟩
  change (∫ x, f x * -(derivative 1 (derivative 1 g) x +
      derivative Complex.I (derivative Complex.I g) x)) =
      ∫ x, derivative 1 f x * derivative 1 g x + derivative Complex.I f x * derivative Complex.I g x
  calc
    _ = ∫ x, f x * -(derivative 1 (derivative 1 G) x +
        derivative Complex.I (derivative Complex.I G) x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z ↦ by
        by_cases hz : z ∈ tsupport f
        · simp only [hSecond z hz]
        · simp [(hZero z hz).1])
    _ = ∫ x, derivative 1 f x * derivative 1 G x +
        derivative Complex.I f x * derivative Complex.I G x :=
      euclidean_green_global hf hG hc
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z ↦ by
        by_cases hz : z ∈ tsupport f
        · simp only [hFirst z hz]
        · simp [derivative, (hZero z hz).2])

end WP.Analysis.CompactMinmax
