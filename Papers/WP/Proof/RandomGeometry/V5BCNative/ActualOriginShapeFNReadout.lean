import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginIntrinsicShapeCode
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginSampledTraceCentre
import Papers.WP.Proof.Local.WeilPetersson.FNCoordinates

/-! Fixed original cuff and sampled transverse route words read a
length and a physical centered twist on each finite shape code. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements

namespace WP.V5.Brownian.BC

/-- The absolute trace of a true finite holonomy word in intrinsic shape coordinates. -/
def actualOriginIntrinsicAbsoluteTrace {k : ℕ} (W : ActualOriginIntrinsicRouteCode k)
    (x : Fin k → ℝ) : ℝ := |Matrix.trace (actualOriginIntrinsicRoute W x).val|

/-- The actual trace readout is differentiable on the axial route domain. -/
theorem actual_origin_intrinsic_absolute_trace_differentiableOn {k : ℕ}
    (W : ActualOriginIntrinsicRouteCode k) :
    DifferentiableOn ℝ (actualOriginIntrinsicAbsoluteTrace W)
      {x | (∀ w ∈ W, ∀ l, 0 < actualOriginIntrinsicEdge (w.2.1 l) x) ∧
        2 < actualOriginIntrinsicAbsoluteTrace W x} := by
  intro x hx
  let U : Set (Fin k → ℝ) := {y | (∀ w ∈ W, ∀ l, 0 < actualOriginIntrinsicEdge (w.2.1 l) y) ∧
      2 < actualOriginIntrinsicAbsoluteTrace W y}
  have hx' : x ∈ U := hx
  have hNe : Matrix.trace (actualOriginIntrinsicRoute W x).val ≠ 0 := by
    intro h
    have ht := hx'.2
    rw [actualOriginIntrinsicAbsoluteTrace,h,abs_zero] at ht
    norm_num at ht
  have hTrace : DifferentiableWithinAt ℝ
      (fun y => Matrix.trace (actualOriginIntrinsicRoute W y).val) U x := by
    have ha := (actual_origin_intrinsic_route_entries_differentiableOn W 0 0 x hx'.1).mono
      (fun _ (hy : _ ∈ U) => hy.1)
    have hb := (actual_origin_intrinsic_route_entries_differentiableOn W 1 1 x hx'.1).mono
      (fun _ (hy : _ ∈ U) => hy.1)
    convert ha.add hb using 1
    funext y
    exact Matrix.trace_fin_two (actualOriginIntrinsicRoute W y).val
  exact (differentiableAt_abs hNe).comp_differentiableWithinAt x hTrace

/-- The selected cuff route and three original transverse route words for each cuff. -/
abbrev ActualOriginShapeFNCode (g n k : ℕ) :=
  Fin (pantsDimension g n) → Fin 4 → ActualOriginIntrinsicRouteCode k

/-- The exact differentiable data domain of an original axial route with its true shape. -/
def actualOriginShapeFNTraceDomain {k : ℕ} (W : ActualOriginIntrinsicRouteCode k) :
    Set (Fin k → ℝ) :=
  {x | (∀ w ∈ W, ∀ l, 0 < actualOriginIntrinsicEdge (w.2.1 l) x) ∧
    2 < actualOriginIntrinsicAbsoluteTrace W x}

/-- The original cuff's physical closed-geodesic length, read from its exact route. -/
def actualOriginIntrinsicCuffLength {k : ℕ} (W : ActualOriginIntrinsicRouteCode k)
    (x : Fin k → ℝ) : ℝ := 2 * Real.arcosh (actualOriginIntrinsicAbsoluteTrace W x/2)

/-- An actual physical cuff length is differentiable in its original shape words. -/
theorem actual_origin_intrinsic_cuff_length_differentiableOn {k : ℕ}
    (W : ActualOriginIntrinsicRouteCode k) :
    DifferentiableOn ℝ (actualOriginIntrinsicCuffLength W) (actualOriginShapeFNTraceDomain W) := by
  intro x hx
  have ht : 2 < actualOriginIntrinsicAbsoluteTrace W x := hx.2
  have hd : actualOriginIntrinsicAbsoluteTrace W x/2 ∈ Ioi (1 : ℝ) := by
    rw [mem_Ioi]
    linarith only [ht]
  have h := actual_origin_intrinsic_absolute_trace_differentiableOn W x hx
  have hInner : DifferentiableWithinAt ℝ (fun y => actualOriginIntrinsicAbsoluteTrace W y/2)
      (actualOriginShapeFNTraceDomain W) x := by
    simp only [div_eq_mul_inv]
    exact h.mul (differentiableWithinAt_const _)
  have hArcosh : DifferentiableWithinAt ℝ
      (fun y => Real.arcosh (actualOriginIntrinsicAbsoluteTrace W y/2))
      (actualOriginShapeFNTraceDomain W) x := by
    have hh := (Real.differentiableAt_arcosh hd).comp_differentiableWithinAt x hInner
    simpa only [Function.comp_def] using hh
  exact (differentiableWithinAt_const _).mul hArcosh

/-- The two original physical transverse coefficients on a fixed shape code. -/
def actualOriginIntrinsicTransverseCoefficients {k : ℕ}
    (W : Fin 4 → ActualOriginIntrinsicRouteCode k)
    (r : ℝ) (x : Fin k → ℝ) : ℝ × ℝ :=
  actualOriginTraceCoefficientSamples (actualOriginIntrinsicCuffLength (W 0) x) r
    (actualOriginIntrinsicAbsoluteTrace (W 1) x) (actualOriginIntrinsicAbsoluteTrace (W 2) x)
    (actualOriginIntrinsicAbsoluteTrace (W 3) x)

/-- The coordinates read the original centered twist by the negative logarithmic center. -/
def actualOriginIntrinsicShapeFN {g n k : ℕ} (W : ActualOriginShapeFNCode g n k)
    (r : Fin (pantsDimension g n) → ℝ) (x : Fin k → ℝ) : FNCoordinateSpace g n :=
  (fun j => actualOriginIntrinsicCuffLength (W j 0) x, fun j =>
    let A := actualOriginIntrinsicTransverseCoefficients (W j) (r j) x
    Neg.neg (Real.log (A.2/A.1)/(2*r j)))

/-- The native relative shape domain for all selected cuff and transverse words. -/
def actualOriginIntrinsicShapeFNDomain {g n k : ℕ} (W : ActualOriginShapeFNCode g n k)
    (r : Fin (pantsDimension g n) → ℝ) : Set (Fin k → ℝ) :=
  {x | ∀ j, (∀ l, x ∈ actualOriginShapeFNTraceDomain (W j l)) ∧
    0 < actualOriginIntrinsicCuffLength (W j 0) x ∧
    0 < (actualOriginIntrinsicTransverseCoefficients (W j) (r j) x).1 ∧
    0 < (actualOriginIntrinsicTransverseCoefficients (W j) (r j) x).2}

set_option maxHeartbeats 1300000 in
-- The dependent original finite word family is read in the full FN product.
/-- The exact intrinsic map into genuine centered FN coordinates is
pointwise differentiable on all admissible positive axial readouts. -/
theorem actual_origin_intrinsic_shape_fn_differentiableOn {g n k : ℕ}
    (W : ActualOriginShapeFNCode g n k) (r : Fin (pantsDimension g n) → ℝ)
    (hr : ∀ j, 0 < r j) :
    DifferentiableOn ℝ (actualOriginIntrinsicShapeFN W r) (actualOriginIntrinsicShapeFNDomain W r) := by
  let U := actualOriginIntrinsicShapeFNDomain W r
  intro x hx
  have h (j) (l : Fin 4) : U ⊆ actualOriginShapeFNTraceDomain (W j l) :=
    fun y hy => (hy j).1 l
  have hLen (j) := (actual_origin_intrinsic_cuff_length_differentiableOn (W j 0) x
    (h j 0 hx)).mono (h j 0)
  apply DifferentiableWithinAt.prodMk
  · exact differentiableWithinAt_pi.mpr hLen
  · apply differentiableWithinAt_pi.mpr
    intro j
    let L := actualOriginIntrinsicCuffLength (W j 0)
    let E (y : Fin k → ℝ) := Real.exp (r j*L y)
    let F (y : Fin k → ℝ) := Real.exp (-(r j*L y))
    let T (l : Fin 4) := actualOriginIntrinsicAbsoluteTrace (W j l)
    have hT (l : Fin 4) := (actual_origin_intrinsic_absolute_trace_differentiableOn (W j l) x
      (h j l hx)).mono (h j l)
    have hE : DifferentiableWithinAt ℝ E U x :=
      Real.differentiableAt_exp.comp_differentiableWithinAt x ((differentiableWithinAt_const _).mul (hLen j))
    have hF : DifferentiableWithinAt ℝ F U x :=
      Real.differentiableAt_exp.comp_differentiableWithinAt x (((differentiableWithinAt_const _).mul (hLen j)).neg)
    have hL : 0 < L x := (hx j).2.1
    have hNe : E x+F x-2 ≠ 0 ∧ E x-F x ≠ 0 :=
      actual_origin_exp_separated_samples (r j*L x) (mul_pos (hr j) hL)
    let A (y : Fin k → ℝ) := (T 3 y+T 1 y-2*T 2 y)/(E y+F y-2)
    let B (y : Fin k → ℝ) := (T 3 y-T 1 y)/(E y-F y)
    have hNum : DifferentiableWithinAt ℝ (fun y => T 3 y+T 1 y-2*T 2 y) U x :=
      ((hT 3).add (hT 1)).sub ((differentiableWithinAt_const _).mul (hT 2))
    have hDen : DifferentiableWithinAt ℝ (fun y => E y+F y-2) U x :=
      (hE.add hF).sub (differentiableWithinAt_const _)
    have hDenNe : (fun y : Fin k → ℝ => E y+F y-2) x ≠ 0 := hNe.1
    have hInv : DifferentiableWithinAt ℝ (fun y => (E y+F y-2)⁻¹) U x :=
      (differentiableAt_inv hDenNe).comp_differentiableWithinAt x hDen
    have hA : DifferentiableWithinAt ℝ A U x := by
      simp only [A,div_eq_mul_inv]
      exact hNum.mul hInv
    have hDiffNe : (fun y : Fin k → ℝ => E y-F y) x ≠ 0 := hNe.2
    have hDiffInv : DifferentiableWithinAt ℝ (fun y => (E y-F y)⁻¹) U x :=
      (differentiableAt_inv hDiffNe).comp_differentiableWithinAt x (hE.sub hF)
    have hB : DifferentiableWithinAt ℝ B U x := by
      simp only [B,div_eq_mul_inv]
      exact ((hT 3).sub (hT 1)).mul hDiffInv
    have h₁ : DifferentiableWithinAt ℝ (fun y => (A y+B y)/2) U x := by
      simp only [div_eq_mul_inv]
      exact (hA.add hB).mul (differentiableWithinAt_const _)
    have h₂ : DifferentiableWithinAt ℝ (fun y => (A y-B y)/2) U x := by
      simp only [div_eq_mul_inv]
      exact (hA.sub hB).mul (differentiableWithinAt_const _)
    have hp₁ : 0 < (A x+B x)/2 := (hx j).2.2.1
    have hp₂ : 0 < (A x-B x)/2 := (hx j).2.2.2
    have hAInv : DifferentiableWithinAt ℝ (fun y => ((A y+B y)/2)⁻¹) U x :=
      (differentiableAt_inv hp₁.ne').comp_differentiableWithinAt x h₁
    have hI : DifferentiableWithinAt ℝ (fun y => ((A y-B y)/2)/((A y+B y)/2)) U x := by
      simp only [div_eq_mul_inv]
      exact h₂.mul hAInv
    have hO := (Real.differentiableAt_log (div_pos hp₂ hp₁).ne').comp_differentiableWithinAt x hI
    change DifferentiableWithinAt ℝ (fun y => -(Real.log (((A y-B y)/2)/((A y+B y)/2))/(2*r j))) U x
    simp only [div_eq_mul_inv] at hO ⊢
    exact (hO.mul (differentiableWithinAt_const _)).neg

end WP.V5.Brownian.BC
