import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleComplexMean
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleDerivative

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


def waistShift (i : I) (r : ℝ) (u : A) : A := u + Pi.single i r

omit [Fintype I] in
theorem waistShift_sum (i : I) (r s : ℝ) (u : A) :
    waistShift i r (waistShift i s u) = waistShift i (r + s) u := by
  ext j
  by_cases h : j = i
  · subst j
    simp only [waistShift, Pi.add_apply, Pi.single_eq_same]
    abel
  simp [waistShift, h]

omit [Fintype I] in
theorem waistShift_comm (i j : I) (r s : ℝ) (u : A) :
    waistShift i r (waistShift j s u) = waistShift j s (waistShift i r u) :=
  add_right_comm _ _ _

theorem waistShift_regular (i : I) :
    ContDiff ℝ 1 (fun p : (A) × ℝ => waistShift i p.2 p.1) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i <;> simp only [waistShift, Pi.add_apply, Pi.single_apply, h,
    ↓reduceIte] <;> fun_prop

def waistMean (k : ℝ) : List I → ((A) → ℂ) → (A) → ℂ
  | [], f, u => f u
  | i :: S, f, u =>
    (∫ r in (0 : ℝ)..k, waistMean k S f (waistShift i r u)) / (k : ℂ)

theorem waistMean_regular (S : List I) {k : ℝ} (hk : 0 < k)
    {f : E → (A) → ℂ} (hf : ∀ u, ContDiffAt ℝ 1 (uncurry f) (x, u)) (u : A) :
    ContDiffAt ℝ 1 (uncurry (fun y => waistMean k S (f y))) (x, u) := by
  induction S generalizing u with
  | nil => exact hf u
  | cons i S ih =>
    let F := fun p : (E × (A)) × ℝ => waistMean k S (f p.1.1) (waistShift i p.2 p.1.2)
    have hF (r : ℝ) : ContDiffAt ℝ 1 F ((x, u), r) := by
      let G := fun p : (E × (A)) × ℝ => (p.1.1, waistShift i p.2 p.1.2)
      have hG : ContDiff ℝ 1 G := (contDiff_fst.comp contDiff_fst).prodMk
        ((waistShift_regular i).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
      exact (ih (waistShift i r u)).comp (f := G) ((x, u), r) hG.contDiffAt
    exact (integral_regular hk.le hF).div_const (k : ℂ)

theorem waistMean_smooth (S : List I) {k : ℝ} (hk : 0 < k)
    {f : (A) → ℂ} (hf : ∀ u, ContDiffAt ℝ 1 f u) : ContDiff ℝ 1 (waistMean k S f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  have hf' (v) : ContDiffAt ℝ 1 (uncurry (fun _ : ℝ => f)) (0, v) :=
    (hf v).comp (f := Prod.snd) _ contDiffAt_snd
  exact (waistMean_regular S hk hf' u).comp (f := fun y => ((0 : ℝ), y)) _
    (contDiffAt_const.prodMk contDiffAt_id)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
