import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeNodeChartBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeDifferentialUniqueness
import Mathlib.RingTheory.Kaehler.TensorProduct

/-! Coordinate readout of the original fundamental differential on an
actual node chart commutes with every change of the relative base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KaehlerDifferential TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R C B : Type} [CommRing R] [CommRing C] [CommRing B] [Algebra R B]
  (L : ActualAffineRelativeNodeChartMaps R C B)

private abbrev N := NodeTensor.CoordinateRing C L.smoothing

private abbrev q (i : Fin 2) := L.coordinate (actualNodeOrderedCoordinate C L.smoothing i)

private abbrev coefficientMap : C →+* B := L.coordinate.comp (algebraMap C (N L))

set_option maxHeartbeats 900000 in
-- Compare the original native Ext frame with the tensor-extended frame.
/-- In the original frame the first branch differential reads its coordinate
and the second branch differential reads the negative of its coordinate. -/
theorem actualAffineNodeDifferentialFrame_ordered (i : Fin 2) :
    actualAffineNodeDifferentialFrame L (D R B (q L i)) =
      ![q L 0, -q L 1] i := by
  let : Algebra R C := L.coefficient.toAlgebra
  let : Algebra (N L) B := L.coordinate.toAlgebra
  let : Algebra C B := (coefficientMap L).toAlgebra
  let : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' L.ground_eq.symm
  let : IsScalarTower C (N L) B := IsScalarTower.of_algebraMap_eq' rfl
  let := L.coefficient_etale.toAlgebra
  let := L.coordinate_etale.toAlgebra
  let := actualUniversalNodeNativeAdjunctionModule C L.smoothing
  let frame := actualEtaleNodeAdjunctionFrame C L.smoothing B
  let μ := actualEtaleNodeGroundFundamentalDifferential R C B L.smoothing
  apply frame.injective
  change frame (frame.symm (μ (D R B (algebraMap (N L) B
    (actualNodeOrderedCoordinate C L.smoothing i))))) = _
  rw [LinearEquiv.apply_symm_apply]
  rw [show μ (D R B (algebraMap (N L) B (actualNodeOrderedCoordinate C L.smoothing i))) =
      (1 : B) ⊗ₜ[N L] actualNodeFundamentalDifferential C L.smoothing
        (D C (N L) (actualNodeOrderedCoordinate C L.smoothing i)) from
    actualEtaleNodeGroundFundamentalDifferential_D R C B L.smoothing _]
  fin_cases i
  · change (1 : B) ⊗ₜ[N L] actualNodeFundamentalDifferential C L.smoothing
        (D C (N L) (actualNodeOrderedCoordinate C L.smoothing 0)) =
      frame (algebraMap (N L) B (actualNodeOrderedCoordinate C L.smoothing 0))
    rw [actualNodeOrderedCoordinate_zero, actualNodeFundamentalDifferential_D_X]
    exact (actualEtaleNodeAdjunctionFrame_algebraMap C L.smoothing B _).symm
  · change (1 : B) ⊗ₜ[N L] actualNodeFundamentalDifferential C L.smoothing
        (D C (N L) (actualNodeOrderedCoordinate C L.smoothing 1)) =
      frame (-algebraMap (N L) B (actualNodeOrderedCoordinate C L.smoothing 1))
    have hy := (actualEtaleNodeAdjunctionFrame_algebraMap C L.smoothing B
      (-actualNodeOrderedCoordinate C L.smoothing 1)).symm
    rw [actualNodeOrderedCoordinate_one] at hy
    rw [actualNodeOrderedCoordinate_one, actualNodeFundamentalDifferential_D_Y]
    simpa only [map_neg] using hy

variable (S : Type) [CommRing S] [Algebra R S]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

set_option maxHeartbeats 900000 in
-- The relative chart carries both scalar structures through the derivative.
/-- The literal scalar-extended fundamental differential on every original
Kähler differential, read in its two genuine chart frames. -/
theorem actualAffineNodeDifferentialFrame_baseChange (ω : Ω[B⁄R]) :
    actualAffineNodeDifferentialFrame (L.baseChange S)
      (KaehlerDifferential.map R S B (S ⊗[R] B) ω) =
        Algebra.TensorProduct.includeRight (R := R) (A := S)
          (actualAffineNodeDifferentialFrame L ω) := by
  let : Algebra R C := L.coefficient.toAlgebra
  let : Algebra (N L) B := L.coordinate.toAlgebra
  let : Algebra C B := (coefficientMap L).toAlgebra
  let : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' L.ground_eq.symm
  let : IsScalarTower C (N L) B := IsScalarTower.of_algebraMap_eq' rfl
  let := L.coefficient_etale.toAlgebra
  let := L.coordinate_etale.toAlgebra
  let P := actualEtaleNodeGroundDifferentialProjection R C B L.smoothing
  let Q := KaehlerDifferential.map R S B (S ⊗[R] B)
  let F := (actualAffineNodeDifferentialFrame (L.baseChange S)).restrictScalars B
  let G := Algebra.linearMap B (S ⊗[R] B)
  have h : (F.comp Q).comp P = (G.comp (actualAffineNodeDifferentialFrame L)).comp P := by
    apply (Pi.basisFun B (Fin 2)).ext
    intro i
    change F (Q (P (Pi.basisFun B (Fin 2) i))) =
      G (actualAffineNodeDifferentialFrame L (P (Pi.basisFun B (Fin 2) i)))
    have hP : P (Pi.basisFun B (Fin 2) i) = D R B (q L i) :=
      actualEtaleNodeGroundDifferentialProjection_basis R C B L.smoothing i
    rw [hP]
    have hQ : Q (D R B (q L i)) = D S (S ⊗[R] B) (algebraMap B (S ⊗[R] B) (q L i)) :=
      KaehlerDifferential.map_D R S B (S ⊗[R] B) _
    rw [hQ]
    have hcoord := L.baseChangeCoordinate_ordered (S := S) i
    have hcompare : algebraMap B (S ⊗[R] B) (q L i) = q (L.baseChange S) i :=
      hcoord.symm
    rw [hcompare]
    change actualAffineNodeDifferentialFrame (L.baseChange S)
        (D S (S ⊗[R] B) (q (L.baseChange S) i)) =
      Algebra.TensorProduct.includeRight (R := R) (A := S)
        (actualAffineNodeDifferentialFrame L (D R B (q L i)))
    rw [actualAffineNodeDifferentialFrame_ordered, actualAffineNodeDifferentialFrame_ordered]
    fin_cases i
    · exact L.baseChangeCoordinate_ordered (S := S) 0
    · change -q (L.baseChange S) 1 =
        Algebra.TensorProduct.includeRight (R := R) (A := S) (-q L 1)
      rw [map_neg]
      exact congrArg Neg.neg (L.baseChangeCoordinate_ordered (S := S) 1)
  obtain ⟨z, rfl⟩ := actualEtaleNodeGroundDifferentialProjection_surjective R C B L.smoothing ω
  exact DFunLike.congr_fun h z

end WP.AlgebraicGeometry.UniversalSmoothing
