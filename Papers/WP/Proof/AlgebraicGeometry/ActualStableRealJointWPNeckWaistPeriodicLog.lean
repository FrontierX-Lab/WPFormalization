import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTorusLog
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistWinding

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


theorem zeroWinding_period {f H : ℝ → ℂ} (hc : Continuous H)
    (he : ∀ r, Complex.exp (H r) = f r) (hw : ZeroWinding f)
    {k : ℕ} (hk : 0 < k) (hp : Periodic f (k : ℝ)) :
    Periodic H (k : ℝ) := by
  let F := fun r => H r + (r : ℂ) * Ω
  have hc' : Continuous F := hc.add (by fun_prop)
  have he' (r) : Complex.exp (F r) = f r * wave r := by
    simp only [F, Complex.exp_add, he, wave]
  have hp' : Periodic (fun r => f r * wave r) (k : ℝ) :=
    fun r => by simp only [hp r, wave_period k r]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd := (unitWinding_iff hc' he' hk' hp').mp ((zeroWinding_iff hk hp).mp hw)
  intro r
  have hi := true_increment hc' he' hp' hd r
  simp only [F, Complex.ofReal_add, add_mul, add_assoc, add_left_inj] at hi
  exact hi

omit [Fintype I] in
theorem waist_log_period [Finite I] {w H : (A) → ℂ} (hc : Continuous H)
    (he : ∀ u, Complex.exp (H u) = w u) (i : I)
    (hw : ZeroWinding (fun r => w (waistShift i r 0)))
    {k : ℕ} (hk : 0 < k) (hp : ∀ u, w (waistShift i k u) = w u) :
    ∀ u, H (waistShift i k u) = H u := by
  let _ := Fintype.ofFinite I
  have hp' : Periodic (fun r => w (waistShift i r 0)) (k : ℝ) := by
    intro r
    dsimp only
    rw [add_comm, ← waistShift_sum, hp]
  have hc' : Continuous (fun r => H (waistShift i r 0)) := hc.comp
    ((waistShift_regular i).continuous.comp (continuous_const.prodMk continuous_id))
  have hh : H (waistShift i k 0) = H 0 := by
    have h := zeroWinding_period hc' (fun r => he _) hw hk hp' 0
    simpa [waistShift] using h
  have H' : Continuous (fun u => H (waistShift i k u)) := hc.comp
    ((waistShift_regular i).continuous.comp (continuous_id.prodMk continuous_const))
  have hv := (log_equiv hc H' (r := 1) (fun u => by rw [he, hp, he, mul_one])).1
  intro u
  simpa [hh] using congrFun hv u

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
