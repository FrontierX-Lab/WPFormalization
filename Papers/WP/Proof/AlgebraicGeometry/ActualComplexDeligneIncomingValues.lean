import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFiniteValues

/-! The auxiliary correction is a finite quotient of evaluations of the
auxiliary sections on the original marked divisors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

open _root_.AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {g n k l u v : ℕ} {F : StableMarkedCurveFamily ground g n}
    {x : Triple F} {p : Data x k l} {D : Cut F 3 u} {E : Cut F 2 v}

def evaluate {a b : ℕ} (B : Cut F a b) (D : Cut F 3 u) (E : Cut F 2 v) (i : Fin b) :=
  B.eval i D.eqn / B.eval i E.eqn

theorem incoming_product (h : p.Allowed D E) :
    (incoming h : ℂ) =
      (∏ i, evaluate p.cubic D E i) / ∏ i, evaluate p.quad D E i := by
  rw [incoming, Units.val_div_eq_div_val, Units.val_div_eq_div_val, Units.val_div_eq_div_val]
  unfold evaluate
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  rfl

variable {d : ℕ} {y : Model d}

private theorem hol_prod {m : ℕ} {f : Fin m → Model d → ℂ}
    (h : ∀ i, AnalyticAt ℂ (f i) y) (s : Finset (Fin m)) :
    AnalyticAt ℂ (fun z => ∏ i ∈ s, f i z) y := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact analyticAt_const
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (h i).mul ih

theorem holomorphic_incoming {P : Fin k → Model d → ℂ} {Q : Fin l → Model d → ℂ}
    (hp : ∀ i, AnalyticAt ℂ (P i) y) (hq : ∀ i, AnalyticAt ℂ (Q i) y)
    (h : p.Allowed D E) (he : ∀ i, Q i y = evaluate p.quad D E i) :
    AnalyticAt ℂ (fun z => (∏ i, P i z) / ∏ i, Q i z) y := by
  have hn := (incoming h).ne_zero
  rw [incoming_product h] at hn
  apply (hol_prod hp _).div (hol_prod hq _)
  simpa only [he] using (div_ne_zero_iff.mp hn).2

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
