import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticMoment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDisintegration
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProduct
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreProduct

/-! Fibre integration of the cube of the actual moving cotangent curvature.
The test on the unmarked genus-three atlas is the fourth power of the logarithmic curvature. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry WP.Geometry.Cohomology MeasureTheory
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open ComplexEtale Pieces Forget Forget.Descent Drop Collision Collision.FibrePatch

attribute [local instance] finiteType
attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

section Forms

variable {g n e : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y e} (R : P.Pairs) {L : OpenComplexLineFrames (realDiagram R)}
    (c : OpenComplexLineConnection (realDiagram R) L)

def curvaturePair : (realDiagram R).closedForms 4 :=
  (realDiagram R).closedWedge 2 2 ⟨c.curvature,c.differential_curvature⟩
    ⟨c.curvature,c.differential_curvature⟩

def curvatureCube : (realDiagram R).closedForms 6 :=
  (realDiagram R).closedWedge 4 2 (curvaturePair R c) ⟨c.curvature,c.differential_curvature⟩

def curvatureFourth : (realDiagram R).closedForms 8 :=
  (realDiagram R).closedWedge 4 4 (curvaturePair R c) (curvaturePair R c)

set_option synthInstance.maxHeartbeats 170000 in
-- Identify all direct sum instances of the quotient of closed forms.
set_option maxHeartbeats 1500000 in
-- Multiplication of homogeneous classes involves two transports of graded indices.
theorem cube_form : c.inEvenRing ^ 3 = incForm R 3 (curvatureCube R c) := by
  let C := realDiagram R
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := C.evenClassGCommRing.toGCommSemiring
  rw [pow_succ c.inEvenRing 2,FibreCharts.square_form R c]
  unfold OpenComplexLineConnection.inEvenRing incForm
  rw [DirectSum.of_mul_of]
  rfl

set_option synthInstance.maxHeartbeats 170000 in
-- Identify all direct sum instances of the quotient of closed forms.
set_option maxHeartbeats 1500000 in
-- Multiplication of homogeneous classes involves two transports of graded indices.
theorem fourth_form : c.inEvenRing ^ 4 = incForm R 4 (curvatureFourth R c) := by
  let C := realDiagram R
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := C.evenClassGCommRing.toGCommSemiring
  rw [pow_add c.inEvenRing 2 2,FibreCharts.square_form R c]
  unfold incForm
  rw [DirectSum.of_mul_of]
  rfl

end Forms

private theorem pull_split {A B : Type} [CommRing A] [CommRing B]
    (F : A →+* B) (a : A) (w : B) (b : Fin 1 → B) (h : w = F a + b 0) :
    mixedPull 3 4 (0 : Fin 0 → ℕ) B w b = b 0 ^ 3 * F (a ^ 4) := by
  simp only [mixedPull,FullInclusion.product,Fin.prod_univ_succ,Collision.prepend,
    Fin.cons_zero,Finset.univ_eq_empty,Finset.prod_empty,one_mul,h,add_sub_cancel_right,
    map_pow,mul_comm]

section Moving

variable {g : ℕ} (H : 2 < 2 * g + 0)
local notation "R" => comparisons H
local notation "S" => arrows H
local notation "F" => markedProjection H
local notation "b" => sourceConnections H
local notation "k" => logarithmicConnection H
local notation "U" => baseCover H
local notation "V" => cover H

set_option maxRecDepth 4096 in
-- Compare the two chart presentations of the cotangent curvature class.
set_option synthInstance.maxHeartbeats 120000 in
-- Use the two canonical closed-form quotient instances.
set_option maxHeartbeats 2200000 in
-- Compare the two real presentations of the moving point family.
theorem moving_cube :
    actualPull H 3 4 0 =
      (realDiagram S).integrateEven (WP.dimension g 1) ((V).pair S)
        (incForm S 3 (curvatureCube S ((b) 0)) * (F).map.pull (incForm R 4
          (curvatureFourth R k))) := by
  rw [actualPull,actual_pairing _ S (atlas (stable_succ H)) V (sourceLog H) b _
    (mixedPull_natural _ _ _)]
  rw [← cube_form S ((b) 0),← fourth_form R k]
  unfold AtlasUnion.pairing
  have h := @pull_split (realDiagram R).evenCohomologyRing (realDiagram S).evenCohomologyRing
       (realDiagram R).evenCohomologyCommRing
      (realDiagram S).evenCohomologyCommRing (F).map.pull (k).inEvenRing (sourceLog H).inEvenRing
      (fun i => ((b) i).inEvenRing) (logarithmic_pull H)
  exact congrArg ((realDiagram S).integrateEven (WP.dimension g 1) ((V).pair S)) h
end Moving

section Cube

private theorem hr : 2 < 2 * 3 + 0 := by decide
local notation "R" => comparisons (g := 3) (n := 0) hr
local notation "S" => arrows (g := 3) (n := 0) hr
local notation "b" => sourceConnections (g := 3) (n := 0) hr
local notation "k" => logarithmicConnection (g := 3) (n := 0) hr
local notation "U" => baseCover (g := 3) (n := 0) hr
local notation "V" => cover (g := 3) (n := 0) hr
local notation "D₀" => dimension_succ (g := 3) (n := 0) hr
local notation "D" => Drop.division (g := 3) (n := 0) hr

/-- Pair the moving-point cubic curvature density with four copies of the base class. -/
def cubeMoment : ℝ :=
    ∑ j, ∫ x, ∑ i, ∫ y, localDensity D₀ V D (p := 6) (q := 8) (by decide)
      (curvatureCube S ((b) 0)).val i j (x,y)
      ((curvatureFourth R k).val.val ((U).normalized R j).target x) ∂parameterMeasure

set_option maxHeartbeats 1300000 in
-- Disintegration along the canonically oriented charts of the moving point family.
theorem fibre_residual :
    cubeMoment = 75899 / 322560 + weightedResidual := by
  refine Eq.trans ?_ first_moments.2.2
  rw [moving_cube]
  exact ((Drop.aligned (g:=3) (n:=0) hr).projected (Drop.oriented hr)
    (p:=3) (q:=4) (by decide) (curvatureCube S ((b) 0)) (curvatureFourth R k)).symm

end Cube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
