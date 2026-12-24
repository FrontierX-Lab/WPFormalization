import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistAngle

/-! Averaging phase corrections over a finite family of commuting short waist flows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
variable {x : E}
local notation "A" => I → ℝ
local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


omit [LocallyCompactSpace E] [NormedSpace ℝ E] [Fintype I] in
theorem log_period_near [Finite I] (S : List I) {H w : E → (A) → ℂ}
    (hc : Continuous (uncurry H))
    (he : ∀ᶠ y in 𝓝 x, ∀ u, Complex.exp (H y u) = w y u)
    {k : ℕ} (hk : 0 < k) (hp : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, ∀ u, w y (waistShift i k u) = w y u)
    (hw : ∀ i ∈ S, ZeroWinding (fun r => w x (waistShift i r 0))) :
    ∀ᶠ y in 𝓝 x, ∀ i ∈ S, ∀ u, H y (waistShift i k u) = H y u := by
  let _ := Fintype.ofFinite I
  have hh (y) : Continuous (H y) := hc.comp (continuous_const.prodMk continuous_id)
  have hg (u) : Continuous (fun y => H y u) := hc.comp (continuous_id.prodMk continuous_const)
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ S
  · have h₀ := waist_log_period (hh x) he.self_of_nhds i (hw i hi) hk (hp.self_of_nhds i hi) 0
    let d := fun y => H y (waistShift i k 0) - H y 0
    have hd : Continuous d := (hg _).sub (hg _)
    have hd₀ : d x = 0 := sub_eq_zero.mpr h₀
    filter_upwards [he, hp, phase_log hd.continuousAt hd₀] with y hy hy' hl _ u
    have hf : Continuous (fun v => H y (waistShift i k v)) := (hh y).comp
      ((waistShift_regular i).continuous.comp (continuous_id.prodMk continuous_const))
    have hq := log_equiv (hh y) hf (r := 1) (fun v => by rw [hy, hy' i hi, hy, mul_one])
    have hq' : Complex.exp (d y) = 1 := hq.2
    rw [hq', Complex.log_one] at hl
    exact (congrFun hq.1 u).trans ((congrArg (H y u + ·) hl.symm).trans (add_zero _))
  exact Eventually.of_forall fun _ h => (hi h).elim

omit [DecidableEq I] [LocallyCompactSpace E] in
theorem log_regular_near {H w : E → (A) → ℂ} (hc : Continuous (uncurry H))
    (he : ∀ᶠ y in 𝓝 x, ∀ u, Complex.exp (H y u) = w y u)
    (hw : ∀ᶠ y in 𝓝 x, ∀ u, ContDiffAt ℝ 1 (uncurry w) (y, u)) :
    ∀ᶠ y in 𝓝 x, ∀ u, ContDiffAt ℝ 1 (uncurry H) (y, u) := by
  filter_upwards [hw, eventually_eventually_nhds.mpr he] with y hy he' u
  apply waist_log_regular hc.continuousAt
  apply (hy u).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (y, u)).eventually he'] with p hp
  exact hp p.2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
