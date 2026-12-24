import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourPeriodAnalytic
import Papers.WP.Proof.Analysis.Painleve.CCH.NativePicardFuchsExact

/-! Actual Prop11 FTC on both pieces. The true join and base identities
cancel all boundary terms; their cancellation is proved, not hypothesized. -/
noncomputable section
namespace WP.Analysis.PainleveNativeLowerContour
open Complex Set Filter MeasureTheory PainleveNativeElliptic
open scoped Topology

lemma lowerContour_bad_parameters {s : ℂ} (hs : s ∈ lowerContourDomain) :
    s ≠ 0 ∧ s ≠ -4 / 3 := by
  constructor <;> intro he
  · have hi := hs.1
    rw [he] at hi
    norm_num at hi
  · have hi := hs.1
    rw [he] at hi
    norm_num at hi

lemma lowerPieceVelocity_ne_zero (arc : Bool) (z : ℂ) : lowerPieceVelocity arc z ≠ 0 := by
  cases arc
  · norm_num [lowerPieceVelocity, lowerLineVelocity]
  · change lowerArcVelocity z ≠ 0
    unfold lowerArcVelocity lowerArcPhase
    exact mul_ne_zero (mul_ne_zero (by norm_num) (neg_ne_zero.mpr
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') I_ne_zero))) (exp_ne_zero _)

lemma lowerPieceRoot_time_tangent (arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (t : ℝ) :
    2 * lowerPieceRoot arc s (t : ℂ) * deriv (lowerPieceRoot arc s) (t : ℂ) =
      (lowerPieceCoordinate arc (t : ℂ) ^ 2 + 2 * lowerPieceCoordinate arc (t : ℂ)) *
        lowerPieceVelocity arc (t : ℂ) := by
  have hR := (lowerPieceRoot_real_analytic arc hs t).differentiableAt.hasDerivAt.comp_ofReal
  have hF := ((nativeCubic_hasDerivAt (lowerPieceCoordinate arc (t : ℂ)) s).comp (t : ℂ)
    (lowerPiece_hasDerivAt arc (t : ℂ))).comp_ofReal
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
    (hR.pow 2).unique (hF.congr_of_eventuallyEq
      (Eventually.of_forall (fun x : ℝ => lowerPieceRoot_square arc s x)))

def lowerPiecePFPrimitive (arc : Bool) (s : ℂ) (t : ℝ) : ℂ :=
  nativeRho s * nativePFPolynomial (lowerPieceCoordinate arc (t : ℂ)) s /
    lowerPieceRoot arc s (t : ℂ)

lemma lowerPiecePFPrimitive_hasDerivAt (arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (t : ℝ) :
    HasDerivAt (lowerPiecePFPrimitive arc s)
      ((1 / lowerPieceRoot arc s (t : ℂ) ^ 3 - nativeRho s * lowerPieceRoot arc s (t : ℂ)) *
        lowerPieceVelocity arc (t : ℂ)) t := by
  let u := lowerPieceCoordinate arc (t : ℂ)
  let r := lowerPieceRoot arc s (t : ℂ)
  let v := deriv (lowerPieceRoot arc s) (t : ℂ)
  let g := lowerPieceVelocity arc (t : ℂ)
  have hr : r ≠ 0 := lowerPieceRoot_ne_zero arc hs t
  have hg : g ≠ 0 := lowerPieceVelocity_ne_zero arc (t : ℂ)
  have ht : 2 * r * v = (u ^ 2 + 2 * u) * g := lowerPieceRoot_time_tangent arc hs t
  have hu : 2 * r * (v / g) = u ^ 2 + 2 * u := by
    field_simp [hg]
    linear_combination ht
  have hb := lowerContour_bad_parameters hs
  have htan := nativePF_tangent_identity u s r (v / g) hb.1 hb.2 hr
    (lowerPieceRoot_square arc s t) hu
  have hP := ((nativePFPolynomial_hasDerivAt u s).comp (t : ℂ)
    (lowerPiece_hasDerivAt arc (t : ℂ))).comp_ofReal
  have hh := (hP.const_mul (nativeRho s)).div
    ((lowerPieceRoot_real_analytic arc hs t).differentiableAt.hasDerivAt.comp_ofReal) hr
  have hcoef : (nativeRho s * (nativePFPolynomialU u s * g) * r -
      nativeRho s * nativePFPolynomial u s * v) / r ^ 2 =
        (1 / r ^ 3 - nativeRho s * r) * g := by
    calc
      _ = (nativeRho s * (nativePFPolynomialU u s * r -
          nativePFPolynomial u s * (v / g)) / r ^ 2) * g := by
        field_simp [hg, hr]
      _ = _ := by rw [htan]
  change HasDerivAt (lowerPiecePFPrimitive arc s)
    ((nativeRho s * (nativePFPolynomialU u s * g) * r -
      nativeRho s * nativePFPolynomial u s * v) / r ^ 2) t at hh
  rwa [hcoef] at hh

lemma lowerPiecePFPrimitive_join {s : ℂ} (hs : s ∈ lowerContourDomain) :
    lowerPiecePFPrimitive false s 1 = lowerPiecePFPrimitive true s 0 := by
  change nativeRho s * nativePFPolynomial (lowerLineCoordinate 1) s / lowerLineRoot s 1 =
    nativeRho s * nativePFPolynomial (lowerArcCoordinate 0) s / lowerArcRoot s 0
  rw [lowerLine_endpoints.2, lowerArc_endpoints.1, lowerContour_join hs]

lemma lowerPiecePFPrimitive_closed {s : ℂ} (hs : s ∈ lowerContourDomain) :
    lowerPiecePFPrimitive true s 1 = lowerPiecePFPrimitive false s 0 := by
  change nativeRho s * nativePFPolynomial (lowerArcCoordinate 1) s / lowerArcRoot s 1 =
    nativeRho s * nativePFPolynomial (lowerLineCoordinate 0) s / lowerLineRoot s 0
  rw [lowerArc_endpoints.2, lowerLine_endpoints.1, lowerContour_closed hs]

lemma lowerPiecePFPrimitive_integral (arc : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain) :
    (∫ t : ℝ in (0 : ℝ)..1,
      (1 / lowerPieceRoot arc s (t : ℂ) ^ 3 - nativeRho s * lowerPieceRoot arc s (t : ℂ)) *
        lowerPieceVelocity arc (t : ℂ)) =
      lowerPiecePFPrimitive arc s 1 - lowerPiecePFPrimitive arc s 0 := by
  have hc : Continuous (fun t : ℝ =>
      (1 / lowerPieceRoot arc s (t : ℂ) ^ 3 - nativeRho s * lowerPieceRoot arc s (t : ℂ)) *
        lowerPieceVelocity arc (t : ℂ)) :=
    ((continuous_const.div ((lowerPieceRoot_real_continuous arc hs).pow 3)
      (fun t => pow_ne_zero 3 (lowerPieceRoot_ne_zero arc hs t))).sub
        (continuous_const.mul (lowerPieceRoot_real_continuous arc hs))).mul
          (lowerPieceVelocity_real_continuous arc)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ht => lowerPiecePFPrimitive_hasDerivAt arc hs t) (hc.intervalIntegrable 0 1)

/-- All four actual endpoint contributions cancel by the original glue theorems. -/
theorem lowerContourPFPrimitive_integral_zero {s : ℂ} (hs : s ∈ lowerContourDomain) :
    (∫ t : ℝ in (0 : ℝ)..1,
      (1 / lowerPieceRoot false s (t : ℂ) ^ 3 - nativeRho s * lowerPieceRoot false s (t : ℂ)) *
        lowerPieceVelocity false (t : ℂ)) +
    (∫ t : ℝ in (0 : ℝ)..1,
      (1 / lowerPieceRoot true s (t : ℂ) ^ 3 - nativeRho s * lowerPieceRoot true s (t : ℂ)) *
        lowerPieceVelocity true (t : ℂ)) = 0 := by
  rw [lowerPiecePFPrimitive_integral false hs, lowerPiecePFPrimitive_integral true hs,
    lowerPiecePFPrimitive_join hs, lowerPiecePFPrimitive_closed hs]
  ring

lemma lowerPiecePFPrimitive_integral_eq_moment (arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) :
    (∫ t : ℝ in (0 : ℝ)..1,
      (1 / lowerPieceRoot arc s (t : ℂ) ^ 3 - nativeRho s * lowerPieceRoot arc s (t : ℂ)) *
        lowerPieceVelocity arc (t : ℂ)) =
      lowerPieceCubicReciprocalPeriod arc s - nativeRho s * lowerPiecePeriod arc s := by
  have he : (fun t : ℝ =>
      (1 / lowerPieceRoot arc s (t : ℂ) ^ 3 - nativeRho s * lowerPieceRoot arc s (t : ℂ)) *
        lowerPieceVelocity arc (t : ℂ)) =
      (fun t : ℝ => lowerPieceVelocity arc (t : ℂ) / lowerPieceRoot arc s (t : ℂ) ^ 3 -
        nativeRho s * (lowerPieceRoot arc s (t : ℂ) * lowerPieceVelocity arc (t : ℂ))) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_sub (lowerPieceCubicReciprocalPeriod_integrable arc hs)
    ((lowerPiecePeriod_integrable arc hs).const_mul (nativeRho s)),
    intervalIntegral.integral_const_mul]
  rfl

/-- The independent actual cubic moment is identified after the actual FTC. -/
theorem nativeLowerContourCubicReciprocalPeriod_eq {s : ℂ} (hs : s ∈ lowerContourDomain) :
    nativeLowerContourCubicReciprocalPeriod s = nativeRho s * nativeLowerContourPeriod s := by
  have he := lowerContourPFPrimitive_integral_zero hs
  rw [lowerPiecePFPrimitive_integral_eq_moment false hs,
    lowerPiecePFPrimitive_integral_eq_moment true hs] at he
  change lowerPieceCubicReciprocalPeriod false s + lowerPieceCubicReciprocalPeriod true s =
    nativeRho s * (lowerPiecePeriod false s + lowerPiecePeriod true s)
  linear_combination he

end WP.Analysis.PainleveNativeLowerContour
