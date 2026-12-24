import Papers.WP.Proof.Spectral.Huang.ActualResolvent.Locality

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ActualResolvent
open Set Filter MeasureTheory TopologicalSpace
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.CauchyCutoff
open scoped _root_.Topology Distributions

/-- The source interval lies INSIDE the unit region of a genuine bump,
while its entire support avoids the real resolvent pole. -/
theorem exists_real_resolvent_test (a v : ℝ) (ha : 0 ≤ a) (hv : a < v) :
    ∃ (chi R : RealTest) (U : Set ℝ), IsOpen U ∧ Icc 0 a ⊆ U ∧
      (∀ x ∈ U, chi x=1) ∧ (∀ x : ℝ, R x=chi x/(v-x)) := by
  let c : ℝ := a/2
  let e : ℝ := (v-a)/4
  have he : 0 < e := by dsimp [e]; linarith
  let f : ContDiffBump c := ⟨c+e, c+2*e, by dsimp [c]; positivity, by linarith⟩
  have hn : v ∉ tsupport (f : ℝ → ℝ) := by
    rw [f.tsupport_eq]
    simp only [Metric.mem_closedBall, Real.dist_eq]
    have hp : 0 < v-c := by dsimp [c]; linarith
    rw [abs_of_pos hp]
    dsimp [f, c, e]
    linarith
  let q : ℝ → ℝ := fun x => f x/(v-x)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x=v
    · subst x
      have hf0 : (f : ℝ → ℝ) =ᶠ[𝓝 v] (fun _ => 0) :=
        notMem_tsupport_iff_eventuallyEq.mp hn
      have hq0 : q =ᶠ[𝓝 v] (fun _ => (0 : ℝ)) := by
        filter_upwards [hf0] with x hfx
        change f x/(v-x)=0
        rw [hfx, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq hq0
    · exact f.contDiffAt.div (contDiff_const.sub contDiff_id).contDiffAt (sub_ne_zero.mpr (Ne.symm hx))
  have hqc : HasCompactSupport q := by
    change HasCompactSupport (fun x => f x*(v-x)⁻¹)
    exact f.hasCompactSupport.mul_right
  let chi : RealTest := ⟨f, f.contDiff, f.hasCompactSupport, subset_univ _⟩
  let R : RealTest := ⟨q, hq, hqc, subset_univ _⟩
  refine ⟨chi, R, Metric.ball c f.rIn, Metric.isOpen_ball, ?_, ?_, fun _ => rfl⟩
  · intro x hx
    simp only [Metric.mem_ball, Real.dist_eq]
    apply abs_lt.mpr
    dsimp [f, c]
    constructor <;> linarith [hx.1, hx.2]
  · intro x hx
    exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)

/-- The literal Cauchy value uses that actual compact test, independently
of the existential support cutoff in the generic representation. -/
theorem cauchy_value_real_resolvent (T : ComplexDistribution)
    (hc : IsCompact (Distribution.dsupport (fun phi : RealTest => T phi)))
    (C : ℂ → ℂ) (hC : CauchyRepresentation T C) (a v : ℝ) (ha : 0 ≤ a) (hv : a < v)
    (hs : Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 a) :
    ∃ (chi R : RealTest) (U : Set ℝ), IsOpen U ∧ Icc 0 a ⊆ U ∧
      (∀ x ∈ U, chi x=1) ∧ (∀ x : ℝ, R x=chi x/(v-x)) ∧ C (v : ℂ)=T R := by
  obtain ⟨chi, R, U, hU, hIU, hone, hR⟩ := exists_real_resolvent_test a v ha hv
  have hvs : (v : ℂ) ∉ Complex.ofReal '' Distribution.dsupport (fun phi : RealTest => T phi) := by
    rintro ⟨x, hx, he⟩
    have hxe : x=v := Complex.ofReal_injective he
    have hh := (hs hx).2
    rw [hxe] at hh
    exact not_le_of_gt hv hh
  obtain ⟨chiB, RB, IB, hchiB, hvalsB, hvalB⟩ := hC (v : ℂ) hvs
  obtain ⟨UB, hUB, hSB, honeB⟩ := hchiB
  have hkerR (x : ℝ) : (((v : ℂ)-(x : ℂ))⁻¹).re=(v-x)⁻¹ := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hkerI (x : ℝ) : (((v : ℂ)-(x : ℂ))⁻¹).im=0 := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_im]
  have hIB : IB=0 := by
    ext x
    rw [(hvalsB x).2, hkerI, mul_zero]
    rfl
  have hTR : T RB=T R := by
    apply pairing_congr_of_equal_near_support T hc RB R
    intro x hx
    filter_upwards [hUB.mem_nhds (hSB hx), hU.mem_nhds (hIU (hs hx))] with y hyB hyU
    rw [(hvalsB y).1, hkerR, honeB y hyB, hR, hone y hyU, one_mul, one_div]
  refine ⟨chi, R, U, hU, hIU, hone, hR, ?_⟩
  rw [hvalB, hTR, hIB, map_zero, mul_zero, add_zero]

end WP.V5.Spectral.ActualResolvent
