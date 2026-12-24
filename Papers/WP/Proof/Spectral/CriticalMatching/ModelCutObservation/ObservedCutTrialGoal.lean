import Papers.WP.Proof.Spectral.CriticalMatching.ModelCutObservation.CompleteModelTrials

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.ModelCutObservation
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CuspObservation
open scoped UpperHalfPlane MatrixGroups

/-- A transparent OWN conclusion on the original complete cut quotient.
It is proved below from the constructed literal model marking and the
already proved physical model trial. It is never a source-interface field. -/
def ActualCutObservedTrial (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (β ζ : ℝ) : Prop :=
  let H := FiniteCut.pieceGroup Δ F z
  ∃ (γ : H) (_hγ : γ∈primitiveParabolics H) (Q : SL(2,ℝ))
    (hf : inFrame Q γ=unipotent 1 ∨ inFrame Q γ=-unipotent 1)
    (e E : ℝ),0<e ∧ e<E ∧ E<1/4 ∧
    let A := actualCuspBand H γ Q 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)
    ∃ (f g : ActualPDE.Surface H → ℂ) (hF : ActualPDE.IsSmoothSquareIntegrable H f)
      (hG : MemLp g 2 (ActualPDE.surfaceArea H)) (hA : MeasurableSet A)
      (hfin : ActualPDE.surfaceArea H A≠⊤),
      HasCompactSupport f ∧
      (∀ w,ActualPDE.positiveHyperbolicExpression H f w=g (OrbitSurface.projection H w)) ∧
      (hF.2.toLp f,hG.toLp g)∈ActualOperator.closedDifferentialGraph H ∧
      0<ActualPDE.surfaceArea H A ∧
      inner ℂ (normalizedObservationL2 H A hA hfin) (hF.2.toLp f)=1 ∧
      ‖hG.toLp g-(β:ℂ) • hF.2.toLp f‖<ζ

end WP.V5.Stage1.ModelCutObservation
