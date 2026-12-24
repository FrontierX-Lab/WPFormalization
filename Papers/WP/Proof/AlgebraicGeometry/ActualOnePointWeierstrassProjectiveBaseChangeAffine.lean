import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedProjectiveBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveMarkNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassZChartScalarAlgebra
import Papers.WP.Proof.AlgebraicGeometry.GradedProjAlgebraEquiv

/-! The affine chart of the original marked projective base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization MvPolynomial
open WP.AlgebraicGeometry
open scoped TensorProduct WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (A B : R)

private abbrev G := grading R A B
private abbrev H := fun i => (G R A B i).baseChange S
private abbrev A' := algebraMap R S A
private abbrev B' := algebraMap R S B
private abbrev f := Spec.map (CommRingCat.ofHom (algebraMap R S))

/-- The first projection from the actual scalar-changed projective curve. -/
abbrev projectiveCurveScalarMorphism :
    projectiveCurve S (A' R S A) (B' R S B) ⟶ projectiveCurve R A B :=
  (projectiveCurveBaseChange R S A B).hom ≫ pullback.fst _ _

private theorem scalarGradedMap_coordinate (i : Fin 3) :
    projectiveRingScalarMap R S A B (variableClass R A B i) =
      variableClass S (A' R S A) (B' R S B) i := by
  rw [variableClass, projectiveRingScalarMap_mk, MvPolynomial.map_X]
  rfl

private abbrev oldZ := variableClass R A B 2
private abbrev newZ := variableClass S (A' R S A) (B' R S B) 2

private def scalarAwayAt (z : CoordinateRing S (A' R S A) (B' R S B))
    (hz : projectiveRingScalarMap R S A B (oldZ R A B) = z) :
    chartRing R A B 2 →+* Away (grading S (A' R S A) (B' R S B)) z :=
  hz ▸ Away.map (projectiveRingScalarMap R S A B) (oldZ R A B)

private abbrev scalarAway :=
  scalarAwayAt R S A B (newZ R S A B) (scalarGradedMap_coordinate R S A B 2)

private theorem scalarAwayAt_comp (z : CoordinateRing S (A' R S A) (B' R S B))
    (hz : projectiveRingScalarMap R S A B (oldZ R A B) = z)
    (hz₁ : z ∈ grading S (A' R S A) (B' R S B) 1)
    (hr : HomogeneousIdeal.irrelevant (grading S (A' R S A) (B' R S B)) ≤
      (HomogeneousIdeal.irrelevant (G R A B)).map (projectiveRingScalarMap R S A B)) :
    Spec.map (CommRingCat.ofHom (scalarAwayAt R S A B z hz)) ≫ intoCurve R A B 2 =
      Proj.awayι (grading S (A' R S A) (B' R S B)) z hz₁ Nat.zero_lt_one ≫
        Proj.map (projectiveRingScalarMap R S A B) hr := by
  subst z
  exact (Proj.awayι_comp_map _ hr Nat.zero_lt_one _ (variableClass_degree_one R A B 2)).symm

private theorem scalarAway_comp :
    Spec.map (CommRingCat.ofHom (scalarAway R S A B)) ≫ intoCurve R A B 2 =
      intoCurve S (A' R S A) (B' R S B) 2 ≫ projectiveCurveScalarMorphism R S A B := by
  obtain ⟨hr, h⟩ := projectiveCurveBaseChange_toSource R S A B
  rw [projectiveCurveScalarMorphism, h]
  exact scalarAwayAt_comp R S A B _ _ _ hr

private theorem scalarAway_ground (a : R) :
    scalarAway R S A B (chartGround R A B 2 a) =
      chartGround S (A' R S A) (B' R S B) 2 (algebraMap R S a) := by
  have hBase : projectiveCurveScalarMorphism R S A B ≫ toBase R A B =
      toBase S (A' R S A) (B' R S B) ≫ f R S := by
    rw [projectiveCurveScalarMorphism, Category.assoc, pullback.condition,
      ← Category.assoc, projectiveCurveBaseChange_toBase]
  have hSpec : Spec.map (CommRingCat.ofHom ((scalarAway R S A B).comp
      (chartGround R A B 2))) = Spec.map (CommRingCat.ofHom
        ((chartGround S (A' R S A) (B' R S B) 2).comp (algebraMap R S))) := by
    calc
      _ = Spec.map (CommRingCat.ofHom (scalarAway R S A B)) ≫
          (intoCurve R A B 2 ≫ toBase R A B) := by
        rw [intoCurve_toBase, ← Spec.map_comp]
        rfl
      _ = (intoCurve S (A' R S A) (B' R S B) 2 ≫
          projectiveCurveScalarMorphism R S A B) ≫ toBase R A B := by
        rw [← Category.assoc, scalarAway_comp]
      _ = _ := by
        rw [Category.assoc, hBase, ← Category.assoc, intoCurve_toBase, f, ← Spec.map_comp]
        rfl
  have hRing := Spec.map_injective hSpec
  exact congrArg (fun q : CommRingCat.of R ⟶
    CommRingCat.of (chartRing S (A' R S A) (B' R S B) 2) => q a) hRing

private theorem scalarAwayAt_coordinate (i : Fin 3)
    (z x : CoordinateRing S (A' R S A) (B' R S B))
    (hz : projectiveRingScalarMap R S A B (oldZ R A B) = z)
    (hx : projectiveRingScalarMap R S A B (variableClass R A B i) = x)
    (hz₁ : z ∈ grading S (A' R S A) (B' R S B) 1)
    (hx₁ : x ∈ grading S (A' R S A) (B' R S B) (1 • (1 : ℕ))) :
    scalarAwayAt R S A B z hz (chartCoordinate R A B 2 i) =
      Away.mk (grading S (A' R S A) (B' R S B)) hz₁ 1 x hx₁ := by
  subst z x
  simp only [scalarAwayAt, chartCoordinate, Away.map_mk]

private theorem scalarAway_coordinate (i : Fin 3) :
    scalarAway R S A B (chartCoordinate R A B 2 i) =
      chartCoordinate S (A' R S A) (B' R S B) 2 i :=
  scalarAwayAt_coordinate R S A B i _ _ (scalarGradedMap_coordinate R S A B 2)
    (scalarGradedMap_coordinate R S A B i) _ _

/-- The scalar map on the actual standard projective open is the literal scalar map
on the monic affine cubic. -/
theorem projectiveCurveScalarMorphism_affine :
    Spec.map (CommRingCat.ofHom
      (((zChartEquiv S (A' R S A) (B' R S B)).symm.toRingHom.comp
        (zChartAlgebraScalarMap (algebraMap R S) A B)).comp (zChartEquiv R A B).toRingHom)) ≫
        intoCurve R A B 2 =
      intoCurve S (A' R S A) (B' R S B) 2 ≫ projectiveCurveScalarMorphism R S A B := by
  let e := zChartEquiv R A B
  let E := zChartEquiv S (A' R S A) (B' R S B)
  let l := zChartAlgebraScalarMap (algebraMap R S) A B
  have hx (i : Fin 3) : l (e (chartCoordinate R A B 2 i)) =
      E (chartCoordinate S (A' R S A) (B' R S B) 2 i) := by
    fin_cases i
    · change l (e (chartCoordinate R A B 2 0)) =
        E (chartCoordinate S (A' R S A) (B' R S B) 2 0)
      have hOld : e (chartCoordinate R A B 2 0) = zChartAlgebraX A B := by
        exact zChartEquiv_coordinate_overRing R A B 0
      have hNew : E (chartCoordinate S (A' R S A) (B' R S B) 2 0) =
          zChartAlgebraX (A' R S A) (B' R S B) := by
        exact zChartEquiv_coordinate_overRing S (A' R S A) (B' R S B) 0
      rw [hOld, hNew]
      exact zChartAlgebraScalarMap_x (algebraMap R S) A B
    · change l (e (chartCoordinate R A B 2 1)) =
        E (chartCoordinate S (A' R S A) (B' R S B) 2 1)
      have hOld : e (chartCoordinate R A B 2 1) = zChartAlgebraY A B := by
        exact zChartEquiv_coordinate_overRing R A B 1
      have hNew : E (chartCoordinate S (A' R S A) (B' R S B) 2 1) =
          zChartAlgebraY (A' R S A) (B' R S B) := by
        exact zChartEquiv_coordinate_overRing S (A' R S A) (B' R S B) 1
      rw [hOld, hNew]
      exact zChartAlgebraScalarMap_y (algebraMap R S) A B
    · change l (e (chartCoordinate R A B 2 2)) =
        E (chartCoordinate S (A' R S A) (B' R S B) 2 2)
      have hOld : e (chartCoordinate R A B 2 2) = 1 := by
        exact zChartEquiv_coordinate_overRing R A B 2
      have hNew : E (chartCoordinate S (A' R S A) (B' R S B) 2 2) =
          1 := by
        exact zChartEquiv_coordinate_overRing S (A' R S A) (B' R S B) 2
      rw [hOld, hNew]
      exact map_one l
  have hRing : (E.symm.toRingHom.comp l).comp e.toRingHom = scalarAway R S A B := by
    let p := chartEval R A B 2
    apply RingHom.ext
    intro v
    obtain ⟨q, rfl⟩ := chartEval_surjective R A B 2 v
    have h : (((E.symm.toRingHom.comp l).comp e.toRingHom).comp p) =
        (scalarAway R S A B).comp p := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change E.symm (l (e (chartEval R A B 2 (MvPolynomial.C a)))) =
          scalarAway R S A B (chartEval R A B 2 (MvPolynomial.C a))
        have hOld : e (chartGround R A B 2 a) = algebraMap R (zChartAlgebra A B) a :=
          zChartEquiv_ground R A B a
        have hChange : l (algebraMap R (zChartAlgebra A B) a) =
            algebraMap S (zChartAlgebra (A' R S A) (B' R S B)) (algebraMap R S a) :=
          zChartAlgebraScalarMap_ground (algebraMap R S) A B a
        have hNew : E (chartGround S (A' R S A) (B' R S B) 2 (algebraMap R S a)) =
            algebraMap S (zChartAlgebra (A' R S A) (B' R S B)) (algebraMap R S a) :=
          zChartEquiv_ground S (A' R S A) (B' R S B) (algebraMap R S a)
        rw [chartEval_C, hOld, hChange, ← hNew, RingEquiv.symm_apply_apply, scalarAway_ground]
      · intro i
        change E.symm (l (e (chartEval R A B 2 (MvPolynomial.X i)))) =
          scalarAway R S A B (chartEval R A B 2 (MvPolynomial.X i))
        rw [chartEval_X, hx, RingEquiv.symm_apply_apply, scalarAway_coordinate]
    exact RingHom.congr_fun h q
  change Spec.map (CommRingCat.ofHom ((E.symm.toRingHom.comp l).comp e.toRingHom)) ≫ _ = _
  rw [hRing]
  exact scalarAway_comp R S A B

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
