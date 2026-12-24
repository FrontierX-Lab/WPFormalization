import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedCotangentFrameIndependence

/-! Marked cotangent classes from the actual algebraic lines on stable
families. The chosen frames and connections do not affect the classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External

namespace WP.AlgebraicGeometry.MarkedCurves.MarkedComplexCharts

variable {I A : Type} {g n : ℕ}
    {C : OpenSmoothChartArrows I A (RealChartPoint (2 * dimension g n))}
    (X : MarkedComplexCharts C g n)
    (R T : ∀ j, X.Frames j)
    (D : ∀ j, OpenComplexLineConnection C (X.line j (R j)))
    (D' : ∀ j, OpenComplexLineConnection C (X.line j (T j)))

def realPsi (j : Fin n) : C.evenClass 1 := (D j).firstChernQuotient

theorem realPsi_eq : X.realPsi R D = X.realPsi T D' := by
  funext j
  exact (X.lineIso j (R j) (T j)).firstChernQuotient_eq (D j) (D' j)

variable [Fintype I] (U : OpenAtlasIntegralCutoff C)
    (G : I → Type) [∀ i, Fintype (G i)]
    (h : C.exactForms (2 * dimension g n) ≤
      LinearMap.ker ((U.topIntegral G).comp (C.closedForms (2 * dimension g n)).subtype))
    (κ ω : C.evenClass 1) (hw : ω = (2 * Real.pi ^ 2) • κ)

/-- For any given top integration by finite quotient charts, with the logarithmic
and WP classes supplied, the psi field comes from marked algebraic cotangents. -/
def classes : DMClasses.{0} g n :=
  C.actualDMClasses (U.cohomologyTopIntegral G h) κ ω (X.realPsi R D) hw

theorem classes_eq :
    X.classes R D U G h κ ω hw = X.classes T D' U G h κ ω hw := by
  unfold classes
  rw [X.realPsi_eq R T D D']

theorem classes_psi (j : Fin n) :
    (X.classes R D U G h κ ω hw).psi j = (D j).inEvenRing := rfl

end WP.AlgebraicGeometry.MarkedCurves.MarkedComplexCharts
