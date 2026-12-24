import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSmoothDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSymbolLogCurvature

/-! Evaluation of the rational sections and reciprocity in the complex determinant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

open MeasureTheory Metric

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n k l u v : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p q : Data x k l} {D : Cut F 3 u} {E : Cut F 2 v}

def logSq (z : ℂˣ) := Real.log (Complex.normSq (z : ℂ))

theorem logSq_div (a b : ℂˣ) : logSq (a / b) = logSq a - logSq b := by
  rw [logSq, Units.val_div_eq_div_val, Complex.normSq_div,
    Real.log_div (Complex.normSq_pos.mpr a.ne_zero).ne' (Complex.normSq_pos.mpr b.ne_zero).ne']
  rfl

def outgoing (h : p.Allowed D E) : ℂˣ :=
  h.cc.left.unit / h.cq.left.unit / (h.qc.left.unit / h.qq.left.unit)

def incoming (h : p.Allowed D E) : ℂˣ :=
  h.cc.right.unit / h.cq.right.unit / (h.qc.right.unit / h.qq.right.unit)

theorem weight (h : p.Allowed D E) : h.weight = outgoing h / incoming h := by
  unfold Data.Allowed.weight weigh Apart.ratio outgoing incoming
  rw [div_div_div_comm h.cc.left.unit, div_div_div_comm h.qc.left.unit,
    div_div_div_comm]

def atPoint (p : Data x k l) {a b : ℕ} (B : Cut F a b) (i : Fin b) :=
  B.eval i p.cubic.eqn / B.eval i p.quad.eqn

theorem quotient (h : p.Allowed D E) :
    (outgoing h : ℂ) = (∏ i, atPoint p D i) / ∏ i, atPoint p E i := by
  rw [outgoing, Units.val_div_eq_div_val, Units.val_div_eq_div_val, Units.val_div_eq_div_val]
  unfold atPoint
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_div_div_comm]
  rfl

/-- The value against each point is a rational function of the four original equations. -/
def relative (p q : Data x k l) {a b : ℕ} (B : Cut F a b) (i : Fin b) :=
  atPoint p B i / atPoint q B i

theorem relative_prod (h : p.Allowed D E) (j : q.Allowed D E) :
    ((outgoing h / outgoing j : ℂˣ) : ℂ) =
      (∏ i, relative p q D i) / ∏ i, relative p q E i := by
  rw [Units.val_div_eq_div_val, quotient h, quotient j, div_div_div_comm]
  unfold relative
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]

theorem log_relative (h : p.Allowed D E) (j : q.Allowed D E) :
    logSq (outgoing h / outgoing j) =
      (∑ i, Real.log (Complex.normSq (relative p q D i))) -
        ∑ i, Real.log (Complex.normSq (relative p q E i)) := by
  have hn := (outgoing h / outgoing j).ne_zero
  rw [relative_prod h j] at hn
  obtain ⟨hD, hE⟩ := div_ne_zero_iff.mp hn
  rw [logSq, relative_prod h j, Complex.normSq_div,
    Real.log_div (Complex.normSq_pos.mpr hD).ne' (Complex.normSq_pos.mpr hE).ne',
    map_prod, map_prod, Real.log_prod, Real.log_prod]
  · exact fun a ha => (Complex.normSq_pos.mpr (Finset.prod_ne_zero_iff.mp hE a ha)).ne'
  · exact fun a ha => (Complex.normSq_pos.mpr (Finset.prod_ne_zero_iff.mp hD a ha)).ne'

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
