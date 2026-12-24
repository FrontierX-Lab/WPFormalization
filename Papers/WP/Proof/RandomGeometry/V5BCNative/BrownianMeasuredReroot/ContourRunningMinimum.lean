import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourMinimumRotationGrid
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourCosts

/-! The exact values of all running minima and reflected coordinates
in the finite measure-preserving contour change. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

/-- Record the minimum before the first gap and after every update
of the running minimum by the next original gap. -/
def contourRunningMinimum : (n : ℕ) → ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ
  | 0, p => fun _ => p.1
  | n + 1, p =>
    Fin.cons p.1 (contourRunningMinimum n (min p.1 (p.2 0), fun i => p.2 i.succ))

theorem contourRunningMinimum_zero (n : ℕ) (p : ℝ × (Fin n → ℝ)) :
    contourRunningMinimum n p 0 = p.1 := by
  cases n <;> simp [contourRunningMinimum]

theorem contourRunningMinimum_succ (n : ℕ) (p : ℝ × (Fin n → ℝ)) (i : Fin n) :
    contourRunningMinimum n p i.succ =
      min (contourRunningMinimum n p i.castSucc) (p.2 i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let q : ℝ × (Fin n → ℝ) := (min p.1 (p.2 0), fun j => p.2 j.succ)
    refine Fin.cases ?_ (fun j => ?_) i
    · change contourRunningMinimum n q 0 = min p.1 (p.2 0)
      exact contourRunningMinimum_zero n q
    · have hCast : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      simpa only [contourRunningMinimum, hCast, Fin.cons_succ] using ih q j

/-- The first recorded value of the transport is exactly the final
running minimum on the original ordered grid. -/
theorem rotateContourMinimumGrid_final (n : ℕ) (p : ℝ × (Fin n → ℝ)) :
    (rotateContourMinimumGrid n p).1 = contourRunningMinimum n p (Fin.last n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rotateContourMinimumGrid, contourRunningMinimum, ← Fin.succ_last, Fin.cons_succ]
    exact ih _

/-- Each transported coordinate is the sum of the neighboring
running minima less the actual original gap minimum. -/
theorem rotateContourMinimumGrid_reflected (n : ℕ) (p : ℝ × (Fin n → ℝ)) (i : Fin n) :
    (rotateContourMinimumGrid n p).2 i =
      contourRunningMinimum n p i.castSucc + contourRunningMinimum n p i.succ - p.2 i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let q : ℝ × (Fin n → ℝ) := (min p.1 (p.2 0), fun j => p.2 j.succ)
    refine Fin.cases ?_ (fun j => ?_) i
    · change p.1 + min p.1 (p.2 0) - p.2 0 =
        p.1 + contourRunningMinimum n q 0 - p.2 0
      rw [contourRunningMinimum_zero]
    · have hCast : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      simpa only [rotateContourMinimumGrid, contourRunningMinimum, rotateContourMinimumPair, hCast,
        Fin.cons_succ] using ih q j

/-- The original lifetime covariance on the concatenated ordered arc
is the smaller of the two actual adjacent arc minima. -/
theorem finiteLifetimeCovariance_concat_ordered (e : C(ℝ, ℝ)) {r s t : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) :
    finiteLifetimeCovariance e r t =
      min (finiteLifetimeCovariance e r s) (finiteLifetimeCovariance e s t) := by
  change sInf ((e : ℝ → ℝ) '' uIcc r t) =
    min (sInf ((e : ℝ → ℝ) '' uIcc r s)) (sInf ((e : ℝ → ℝ) '' uIcc s t))
  rw [uIcc_of_le (hrs.trans hst), uIcc_of_le hrs, uIcc_of_le hst,
    ← Icc_union_Icc_eq_Icc hrs hst, image_union]
  exact csInf_union (isCompact_Icc.image e.continuous).bddBelow ((nonempty_Icc.mpr hrs).image e)
    (isCompact_Icc.image e.continuous).bddBelow ((nonempty_Icc.mpr hst).image e)

/-- On the actual original ordered contour grid, every running minimum
is the covariance from the original starting anchor to that time. -/
theorem contourRunningMinimum_eq_original_covariance (e : C(ℝ, ℝ))
    (r : ℝ) {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : Monotone a) (hr : r ≤ a 0)
    (j : Fin (n + 1)) :
    contourRunningMinimum n (finiteLifetimeCovariance e r (a 0),
        fun i => finiteLifetimeCovariance e (a i.castSucc) (a i.succ)) j =
      finiteLifetimeCovariance e r (a j) := by
  induction j using Fin.induction with
  | zero => exact contourRunningMinimum_zero n _
  | succ i ih =>
    rw [contourRunningMinimum_succ, ih]
    exact (finiteLifetimeCovariance_concat_ordered e (hr.trans (ha (Fin.zero_le _)))
      (ha (show i.castSucc < i.succ from Fin.castSucc_lt_succ).le)).symm

/-- The reflected grid coordinates can be read directly from the
original lifetime covariance, on every successive physical gap. -/
theorem rotateContourMinimumGrid_reflected_original_covariance (e : C(ℝ, ℝ))
    (r : ℝ) {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : Monotone a) (hr : r ≤ a 0) (i : Fin n) :
    (rotateContourMinimumGrid n (finiteLifetimeCovariance e r (a 0),
        fun j => finiteLifetimeCovariance e (a j.castSucc) (a j.succ))).2 i =
      finiteLifetimeCovariance e r (a i.castSucc) + finiteLifetimeCovariance e r (a i.succ) -
        finiteLifetimeCovariance e (a i.castSucc) (a i.succ) := by
  rw [rotateContourMinimumGrid_reflected,
    contourRunningMinimum_eq_original_covariance e r a ha hr i.castSucc,
    contourRunningMinimum_eq_original_covariance e r a ha hr i.succ]

end WP.V5.Brownian.MeasuredReroot
