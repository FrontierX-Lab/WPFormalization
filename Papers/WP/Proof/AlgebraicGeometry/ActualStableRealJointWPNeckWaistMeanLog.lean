import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistInvariant
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleLift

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


omit [LocallyCompactSpace E] in
theorem log_equiv {f g : E → ℂ} {r : ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ u, Complex.exp (g u) = Complex.exp (f u) * r) :
    g = (fun u => f u + (g 0 - f 0)) ∧ Complex.exp (g 0 - f 0) = r := by
  have hr : Complex.exp (g 0 - f 0) = r := by
    rw [Complex.exp_sub, he, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  refine ⟨funext fun u => ?_, hr⟩
  have hc : Continuous (fun t : ℝ => t • u) := by fun_prop
  have hh : (fun t : ℝ => g (t • u)) = fun t => f (t • u) + (g 0 - f 0) := by
    refine same_lift Complex.isCoveringMapOn_exp Complex.continuous_exp
      (hg.comp hc) ((hf.comp hc).add continuous_const) ?_ ?_ ?_
    · exact fun _ => Complex.exp_ne_zero _
    · intro t
      rw [Complex.exp_add, hr, he]
    simp
  simpa using congrFun hh 1

theorem waistMean_exp (S : List I) {k : ℝ} (hk : 0 < k)
    {f g : (A) → ℂ} {r : ℂ} (hf : ∀ u, ContDiffAt ℝ 1 f u) (hg : Continuous g)
    (he : ∀ u, Complex.exp (g u) = Complex.exp (f u) * r) (u : A) :
    Complex.exp (waistMean k S g u) = Complex.exp (waistMean k S f u) * r := by
  have hc := continuous_iff_continuousAt.mpr fun v => (hf v).continuousAt
  obtain ⟨h, h'⟩ := log_equiv hc hg he
  conv_lhs => rw [h, waistMean_add S hk hf, Complex.exp_add, h']

theorem waistMean_exp_fixed (S : List I) {k : ℝ} (hk : 0 < k)
    {f g : (A) → ℂ} (hf : ∀ u, ContDiffAt ℝ 1 f u) (hg : Continuous g)
    (i : I) (hi : i ∈ S) (hp : ∀ u, f (waistShift i k u) = f u) (r : ℝ)
    (he : ∀ u, Complex.exp (g u) = Complex.exp (f (waistShift i r u))) (u : A) :
    Complex.exp (waistMean k S g u) = Complex.exp (waistMean k S f u) := by
  have h : ContDiff ℝ 1 (waistShift i r) :=
    (waistShift_regular i).comp (contDiff_id.prodMk contDiff_const)
  have hf' (v) : ContDiffAt ℝ 1 (f ∘ waistShift i r) v :=
    (hf _).comp _ h.contDiffAt
  have hm := waistMean_exp S hk hf' hg (r := 1)
    (fun v => (he v).trans (mul_one _).symm) u
  rwa [waistMean_shift, waistMean_fixed S k f i hi hp, mul_one] at hm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
