import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Compact

/-! The first collision of a locally injective exponential on a velocity
ball, and the shortening inequality for its two radial tangents. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set
open scoped InnerProductSpace Topology

namespace WP.V5.Geometry.ConformalNormal.VolumeInjectivity

/-- A first collision exists below any radius carrying a collision,
provided local injectivity still holds on a slightly larger open ball. -/
theorem exists_first_radial_collision {M : Type*} [TopologicalSpace M] [T2Space M]
    {F : ℂ → M} {R r : ℝ} (hRr : R < r)
    (hF : ContinuousOn F (ball (0 : ℂ) r))
    (hLoc : ∀ x ∈ ball (0 : ℂ) r, ∃ U ∈ 𝓝 x, InjOn F U)
    {u v : ℂ} (hu : ‖u‖ < R) (hv : ‖v‖ < R) (hne : u ≠ v) (hEq : F u = F v) :
    ∃ x y : ℂ, x ≠ y ∧ F x = F y ∧ ‖x‖ < R ∧ ‖y‖ < R ∧
      ∀ a b : ℂ, ‖a‖ ≤ R → ‖b‖ ≤ R → a ≠ b → F a = F b →
        max ‖x‖ ‖y‖ ≤ max ‖a‖ ‖b‖ := by
  let D := closedBall (0 : ℂ) R
  let C := D ×ˢ D
  let S : Set (ℂ × ℂ) := {q ∈ C | q.1 ≠ q.2 ∧ F q.1 = F q.2}
  let radius (q : ℂ × ℂ) := max ‖q.1‖ ‖q.2‖
  have hC : IsCompact C := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hSrc : D ⊆ ball (0 : ℂ) r := closedBall_subset_ball hRr
  have hS : IsClosed S := by
    apply isClosed_of_closure_subset
    intro q hq
    have hqC : q ∈ C := closure_minimal (fun _ h ↦ h.1) hC.isClosed hq
    have ha : q.1 ∈ ball (0 : ℂ) r := hSrc hqC.1
    have hb : q.2 ∈ ball (0 : ℂ) r := hSrc hqC.2
    have hFreq : ∃ᶠ z in 𝓝 q, z ∈ S := mem_closure_iff_frequently.mp hq
    have hNe : q.1 ≠ q.2 := by
      intro hAB
      obtain ⟨U, hU, hInj⟩ := hLoc q.1 ha
      have hNear₁ : ∀ᶠ z : ℂ × ℂ in 𝓝 q, z.1 ∈ U := continuous_fst.continuousAt.eventually_mem hU
      have hU₂ : U ∈ 𝓝 q.2 := hAB ▸ hU
      have hNear₂ : ∀ᶠ z : ℂ × ℂ in 𝓝 q, z.2 ∈ U :=
        continuous_snd.continuousAt.eventually_mem hU₂
      apply hFreq
      filter_upwards [hNear₁, hNear₂] with z ha hb hz
      exact hz.2.1 (hInj ha hb hz.2.2)
    have hIdent : F q.1 = F q.2 := by
      by_contra! hNo
      have hC₁ : ContinuousAt (fun z : ℂ × ℂ ↦ F z.1) q :=
        (hF.continuousAt (isOpen_ball.mem_nhds ha)).comp continuous_fst.continuousAt
      have hC₂ : ContinuousAt (fun z : ℂ × ℂ ↦ F z.2) q :=
        (hF.continuousAt (isOpen_ball.mem_nhds hb)).comp continuous_snd.continuousAt
      have hNear : ∀ᶠ z : ℂ × ℂ in 𝓝 q, F z.1 ≠ F z.2 :=
        (hC₁.prodMk hC₂).eventually_mem ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
          (show (F q.1, F q.2) ∈ {p : M × M | p.1 ≠ p.2} from hNo))
      exact hFreq (hNear.mono fun z hz hS ↦ hz hS.2.2)
    exact ⟨hqC, hNe, hIdent⟩
  have hScomp : IsCompact S := hC.of_isClosed_subset hS (fun _ h ↦ h.1)
  have hMem (x : ℂ) (hx : ‖x‖ ≤ R) : x ∈ D := by
    simpa only [D, mem_closedBall, dist_zero_right] using hx
  have hUV : (u, v) ∈ S := ⟨⟨hMem u hu.le, hMem v hv.le⟩, hne, hEq⟩
  have hRad : Continuous radius := (continuous_norm.comp continuous_fst).max
    (continuous_norm.comp continuous_snd)
  obtain ⟨q, hq, hMin⟩ := hScomp.exists_isMinOn ⟨_, hUV⟩ hRad.continuousOn
  have hBound : max ‖q.1‖ ‖q.2‖ < R := (hMin hUV).trans_lt (max_lt_iff.mpr ⟨hu, hv⟩)
  have hA : ‖q.1‖ < R := (le_max_left _ _).trans_lt hBound
  have hB : ‖q.2‖ < R := (le_max_right _ _).trans_lt hBound
  refine ⟨q.1, q.2, hq.2.1, hq.2.2, hA, hB, fun a b ha hb hne hF ↦ ?_⟩
  exact hMin (show (a, b) ∈ S from ⟨⟨hMem a ha, hMem b hb⟩, hne, hF⟩)

/-- Equal-length terminal velocities can both be shortened by one endpoint
perturbation if they do not point in opposite directions. -/
theorem exists_simultaneous_negative_pairing {v u : ℂ} (hEq : ‖v‖ = ‖u‖)
    (hNe : u ≠ -v) :
    ∃ a : ℂ, ⟪v, a⟫_ℝ < 0 ∧ ⟪u, a⟫_ℝ < 0 := by
  have hSum : v + u ≠ 0 := by
    intro h
    exact hNe (add_eq_zero_iff_eq_neg.mp ((add_comm u v).trans h))
  have hNorm := sq_pos_of_pos (norm_pos_iff.mpr hSum)
  have hsq := norm_add_sq_real v u
  have hInnerV : 0 < ⟪v, v + u⟫_ℝ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq]
    rw [← hEq] at hsq
    nlinarith only [hNorm, hsq]
  have hInnerU : 0 < ⟪u, v + u⟫_ℝ := by
    rw [inner_add_right, real_inner_comm v u, real_inner_self_eq_norm_sq, ← hEq]
    rw [← hEq] at hsq
    nlinarith only [hNorm, hsq]
  exact ⟨-(v + u), by simpa only [inner_neg_right] using neg_neg_of_pos hInnerV,
    by simpa only [inner_neg_right] using neg_neg_of_pos hInnerU⟩

/-- Negative derivative at the endpoint gives strict decrease along every
sufficiently small positive time. -/
theorem eventually_lt_initial_of_hasDerivAt_neg {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : d < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  have h := hf.tendsto_slope_zero_right.eventually (Iio_mem_nhds hd)
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht₀
  change t⁻¹ * (f ((0 : ℝ) + t) - f 0) < 0 at ht
  rw [zero_add] at ht
  have hInv : 0 < t⁻¹ := inv_pos.mpr ht₀
  exact sub_neg.mp (not_le.mp (fun hNonneg ↦ ht.not_ge (mul_nonneg hInv.le hNonneg)))

end WP.V5.Geometry.ConformalNormal.VolumeInjectivity
