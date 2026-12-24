import Papers.WP.Proof.AlgebraicGeometry.ActualPolynomialLaurentChartCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentProjectorFiniteProjectiveCech
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoProjectiveChartsLaurentStabilization
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! The finite model of a stabilized Laurent projector reads the
original difference of the two finite projective charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Finsupp LaurentPolynomial Polynomial

namespace WP.AlgebraicGeometry

variable {R C D E : Type} [CommRing R]
  [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
  [Module R C] [Module R D] [Module R E]
  [Module (Polynomial R) C] [Module (Polynomial R) D]
  [Module (LaurentPolynomial R) E]
/-- A finite free retract of one genuine polynomial chart with the
same split maps on its original Laurent overlap. The sign records
which polynomial coordinate restricts to the inverse coordinate. -/
structure ActualLaurentChartSplit (i : Bool) (r : C →ₗ[R] E) where
  n : ℕ
  chartInclusion : C →ₗ[Polynomial R] (Fin n →₀ Polynomial R)
  chartProjection : (Fin n →₀ Polynomial R) →ₗ[Polynomial R] C
  overlapInclusion : E →ₗ[LaurentPolynomial R] (Fin n →₀ LaurentPolynomial R)
  overlapProjection : (Fin n →₀ LaurentPolynomial R) →ₗ[LaurentPolynomial R] E
  chartSplit : chartProjection.comp chartInclusion = LinearMap.id
  overlapSplit : overlapProjection.comp overlapInclusion = LinearMap.id
  inclusion_restrict : ∀ x, overlapInclusion (r x) =
    actualPolynomialLaurentChartRestriction i (chartInclusion x)
  projection_restrict : ∀ x, overlapProjection (actualPolynomialLaurentChartRestriction i x) =
    r (chartProjection x)

private abbrev P := Polynomial R
private abbrev L := LaurentPolynomial R
private abbrev U (J : Type) : Set (J × ℤ) := {i | 0 ≤ i.2}
private abbrev V (J : Type) : Set (J × ℤ) := {i | i.2 ≤ 0}
private abbrev S {J : Type} (W : Set (J × ℤ)) := Finsupp.supported R R W

variable {r₀ : C →ₗ[R] E} {r₁ : D →ₗ[R] E}
  (A : ActualLaurentChartSplit true r₀) (B : ActualLaurentChartSplit false r₁)

private abbrev J := Fin A.n ⊕ Fin B.n

private abbrev pE : (J A B →₀ Polynomial R) ≃ₗ[Polynomial R]
    (Fin A.n →₀ Polynomial R) × (Fin B.n →₀ Polynomial R) :=
  Finsupp.sumFinsuppLEquivProdFinsupp _

private abbrev lE : (J A B →₀ LaurentPolynomial R) ≃ₗ[LaurentPolynomial R]
    (Fin A.n →₀ LaurentPolynomial R) × (Fin B.n →₀ LaurentPolynomial R) :=
  Finsupp.sumFinsuppLEquivProdFinsupp _

private abbrev posPolyIn : C →ₗ[Polynomial R] (J A B →₀ Polynomial R) :=
  (pE A B).symm.toLinearMap.comp ((LinearMap.inl _ _ _).comp A.chartInclusion)

private abbrev posPolyOut : (J A B →₀ Polynomial R) →ₗ[Polynomial R] C :=
  A.chartProjection.comp ((LinearMap.fst _ _ _).comp (pE A B).toLinearMap)

private abbrev negPolyIn : D →ₗ[Polynomial R] (J A B →₀ Polynomial R) :=
  (pE A B).symm.toLinearMap.comp ((LinearMap.inr _ _ _).comp B.chartInclusion)

private abbrev negPolyOut : (J A B →₀ Polynomial R) →ₗ[Polynomial R] D :=
  B.chartProjection.comp ((LinearMap.snd _ _ _).comp (pE A B).toLinearMap)

private abbrev posLaurentIn : E →ₗ[LaurentPolynomial R] (J A B →₀ LaurentPolynomial R) :=
  (lE A B).symm.toLinearMap.comp ((LinearMap.inl _ _ _).comp A.overlapInclusion)

private abbrev posLaurentOut : (J A B →₀ LaurentPolynomial R) →ₗ[LaurentPolynomial R] E :=
  A.overlapProjection.comp ((LinearMap.fst _ _ _).comp (lE A B).toLinearMap)

private abbrev negLaurentIn : E →ₗ[LaurentPolynomial R] (J A B →₀ LaurentPolynomial R) :=
  (lE A B).symm.toLinearMap.comp ((LinearMap.inr _ _ _).comp B.overlapInclusion)

private abbrev negLaurentOut : (J A B →₀ LaurentPolynomial R) →ₗ[LaurentPolynomial R] E :=
  B.overlapProjection.comp ((LinearMap.snd _ _ _).comp (lE A B).toLinearMap)

private abbrev posProjector :=
  (posLaurentIn A B).comp (posLaurentOut A B)

private abbrev negProjector :=
  (negLaurentIn A B).comp (negLaurentOut A B)

private theorem restrict_posIn (x : C) : posLaurentIn A B (r₀ x) =
    actualPolynomialLaurentChartRestriction true (posPolyIn A B x) := by
  apply Finsupp.ext
  intro k
  cases k with
  | inl k =>
    change ((lE A B).symm (A.overlapInclusion (r₀ x), 0)) (Sum.inl k) =
      (Finsupp.mapRange (actualPolynomialLaurentChartScalar true) (map_zero _)
        ((pE A B).symm (A.chartInclusion x, 0))) (Sum.inl k)
    rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl, Finsupp.mapRange_apply,
      Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl]
    exact DFunLike.congr_fun (A.inclusion_restrict x) k
  | inr k =>
    change ((lE A B).symm (A.overlapInclusion (r₀ x), 0)) (Sum.inr k) =
      (Finsupp.mapRange (actualPolynomialLaurentChartScalar true) (map_zero _)
        ((pE A B).symm (A.chartInclusion x, 0))) (Sum.inr k)
    rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr, Finsupp.mapRange_apply,
      Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr, Finsupp.zero_apply]
    exact (map_zero (actualPolynomialLaurentChartScalar true)).symm

private theorem restrict_negIn (x : D) : negLaurentIn A B (r₁ x) =
    actualPolynomialLaurentChartRestriction false (negPolyIn A B x) := by
  apply Finsupp.ext
  intro k
  cases k with
  | inl k =>
    change ((lE A B).symm (0, B.overlapInclusion (r₁ x))) (Sum.inl k) =
      (Finsupp.mapRange (actualPolynomialLaurentChartScalar false) (map_zero _)
        ((pE A B).symm (0, B.chartInclusion x))) (Sum.inl k)
    rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl, Finsupp.mapRange_apply,
      Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl, Finsupp.zero_apply]
    exact (map_zero (actualPolynomialLaurentChartScalar false)).symm
  | inr k =>
    change ((lE A B).symm (0, B.overlapInclusion (r₁ x))) (Sum.inr k) =
      (Finsupp.mapRange (actualPolynomialLaurentChartScalar false) (map_zero _)
        ((pE A B).symm (0, B.chartInclusion x))) (Sum.inr k)
    rw [Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr, Finsupp.mapRange_apply,
      Finsupp.sumFinsuppLEquivProdFinsupp_symm_inr]
    exact DFunLike.congr_fun (B.inclusion_restrict x) k

private theorem restrict_posOut (v : J A B →₀ Polynomial R) :
    posLaurentOut A B (actualPolynomialLaurentChartRestriction true v) =
      r₀ (posPolyOut A B v) := by
  change A.overlapProjection ((lE A B)
    (actualPolynomialLaurentChartRestriction true v)).1 = _
  have h : ((lE A B) (actualPolynomialLaurentChartRestriction true v)).1 =
      actualPolynomialLaurentChartRestriction true ((pE A B) v).1 := by
    apply Finsupp.ext
    intro k
    rfl
  rw [h]
  exact A.projection_restrict ((pE A B) v).1

private theorem restrict_negOut (v : J A B →₀ Polynomial R) :
    negLaurentOut A B (actualPolynomialLaurentChartRestriction false v) =
      r₁ (negPolyOut A B v) := by
  change B.overlapProjection ((lE A B)
    (actualPolynomialLaurentChartRestriction false v)).2 = _
  have h : ((lE A B) (actualPolynomialLaurentChartRestriction false v)).2 =
      actualPolynomialLaurentChartRestriction false ((pE A B) v).2 := by
    apply Finsupp.ext
    intro k
    rfl
  rw [h]
  exact B.projection_restrict ((pE A B) v).2

private theorem restrict_posProj (v : J A B →₀ Polynomial R) :
    posProjector A B (actualPolynomialLaurentChartRestriction true v) =
      actualPolynomialLaurentChartRestriction true ((posPolyIn A B) (posPolyOut A B v)) :=
  (congrArg (posLaurentIn A B) (restrict_posOut A B v)).trans
    (restrict_posIn A B (posPolyOut A B v))

private theorem restrict_negProj (v : J A B →₀ Polynomial R) :
    negProjector A B (actualPolynomialLaurentChartRestriction false v) =
      actualPolynomialLaurentChartRestriction false ((negPolyIn A B) (negPolyOut A B v)) :=
  (congrArg (negLaurentIn A B) (restrict_negOut A B v)).trans
    (restrict_negIn A B (negPolyOut A B v))

private def splitRangeEquiv {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (j : M →ₗ[R] N) (p : N →ₗ[R] M)
    (h : ∀ x, p (j x) = x) (P : N →ₗ[R] N) (hP : P = j.comp p) : M ≃ₗ[R] P.range where
  toFun x := ⟨j x, j x, by rw [hP]; exact congrArg j (h x)⟩
  invFun x := p x.val
  left_inv := h
  right_inv x := by
    obtain ⟨y, hy⟩ := x.property
    apply Subtype.ext
    change j (p x.val) = x.val
    rw [← hy, hP]
    exact congrArg j (h (p y))
  map_add' x y := Subtype.ext (j.map_add x y)
  map_smul' a x := Subtype.ext (j.map_smul a x)

private abbrev cPos := actualPolynomialLaurentChartCoordinates (R := R) (J := J A B) true
private abbrev cNeg := actualPolynomialLaurentChartCoordinates (R := R) (J := J A B) false
private abbrev cLaurent := actualFreeLaurentCoefficients (R := R) (J := J A B)

private abbrev cP := actualFreeLaurentEndomorphismInCoefficients (posProjector A B)
private abbrev cQ := actualFreeLaurentEndomorphismInCoefficients (negProjector A B)

private theorem cP_mapsTo (x : J A B × ℤ →₀ R) (hx : x ∈ S (R := R) (U (J A B))) :
    cP A B x ∈ S (R := R) (U (J A B)) :=
  actualFreeLaurentEndomorphismInCoefficients_mapsTo_chart true (posProjector A B)
    (((posPolyIn A B).comp (posPolyOut A B)).restrictScalars R) (restrict_posProj A B) ⟨x, hx⟩

private theorem cQ_mapsTo (x : J A B × ℤ →₀ R) (hx : x ∈ S (R := R) (V (J A B))) :
    cQ A B x ∈ S (R := R) (V (J A B)) :=
  actualFreeLaurentEndomorphismInCoefficients_mapsTo_chart false (negProjector A B)
    (((negPolyIn A B).comp (negPolyOut A B)).restrictScalars R) (restrict_negProj A B) ⟨x, hx⟩

variable [IsScalarTower R (Polynomial R) C] [IsScalarTower R (Polynomial R) D]
  [IsScalarTower R (LaurentPolynomial R) E]

private abbrev cPosIn : C →ₗ[R] S (R := R) (U (J A B)) :=
  (cPos A B).toLinearMap.comp ((posPolyIn A B).restrictScalars R)
private abbrev cPosOut : S (R := R) (U (J A B)) →ₗ[R] C :=
  ((posPolyOut A B).restrictScalars R).comp (cPos A B).symm.toLinearMap

private abbrev cNegIn : D →ₗ[R] S (R := R) (V (J A B)) :=
  (cNeg A B).toLinearMap.comp ((negPolyIn A B).restrictScalars R)
private abbrev cNegOut : S (R := R) (V (J A B)) →ₗ[R] D :=
  ((negPolyOut A B).restrictScalars R).comp (cNeg A B).symm.toLinearMap

private abbrev cOverlapIn : E →ₗ[R] (J A B × ℤ →₀ R) :=
  (cLaurent A B).toLinearMap.comp ((posLaurentIn A B).restrictScalars R)
private abbrev cOverlapOut : (J A B × ℤ →₀ R) →ₗ[R] E :=
  ((posLaurentOut A B).restrictScalars R).comp (cLaurent A B).symm.toLinearMap

omit [IsScalarTower R (Polynomial R) D] [IsScalarTower R (LaurentPolynomial R) E] in
private theorem cPos_split (x : C) : cPosOut A B (cPosIn A B x) = x := by
  change posPolyOut A B ((cPos A B).symm ((cPos A B) (posPolyIn A B x))) = x
  rw [LinearEquiv.symm_apply_apply]
  change A.chartProjection ((pE A B) ((pE A B).symm
    (A.chartInclusion x, 0))).1 = x
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun A.chartSplit x

omit [IsScalarTower R (Polynomial R) C] [IsScalarTower R (LaurentPolynomial R) E] in
private theorem cNeg_split (x : D) : cNegOut A B (cNegIn A B x) = x := by
  change negPolyOut A B ((cNeg A B).symm ((cNeg A B) (negPolyIn A B x))) = x
  rw [LinearEquiv.symm_apply_apply]
  change B.chartProjection ((pE A B) ((pE A B).symm
    (0, B.chartInclusion x))).2 = x
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun B.chartSplit x

omit [IsScalarTower R (Polynomial R) C] [IsScalarTower R (Polynomial R) D] in
private theorem cOverlap_split (x : E) : cOverlapOut A B (cOverlapIn A B x) = x := by
  change posLaurentOut A B ((cLaurent A B).symm ((cLaurent A B) (posLaurentIn A B x))) = x
  rw [LinearEquiv.symm_apply_apply]
  change A.overlapProjection ((lE A B) ((lE A B).symm
    (A.overlapInclusion x, 0))).1 = x
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun A.overlapSplit x

omit [IsScalarTower R (Polynomial R) D] [IsScalarTower R (LaurentPolynomial R) E] in
private theorem cP_restrict :
    (cP A B).restrict (cP_mapsTo A B) = (cPosIn A B).comp (cPosOut A B) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let v := (cPos A B).symm x
  have hv : x.val = (cLaurent A B) (actualPolynomialLaurentChartRestriction true v) := by
    rw [← actualPolynomialLaurentChartCoordinates_restrict]
    exact congrArg Subtype.val ((cPos A B).apply_symm_apply x).symm
  change (cLaurent A B) (posProjector A B ((cLaurent A B).symm x.val)) =
    ((cPos A B) (posPolyIn A B (posPolyOut A B v))).val
  rw [hv, LinearEquiv.symm_apply_apply, restrict_posProj]
  exact (actualPolynomialLaurentChartCoordinates_restrict true _).symm

omit [IsScalarTower R (Polynomial R) C] [IsScalarTower R (LaurentPolynomial R) E] in
private theorem cQ_restrict :
    (cQ A B).restrict (cQ_mapsTo A B) = (cNegIn A B).comp (cNegOut A B) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let v := (cNeg A B).symm x
  have hv : x.val = (cLaurent A B) (actualPolynomialLaurentChartRestriction false v) := by
    rw [← actualPolynomialLaurentChartCoordinates_restrict]
    exact congrArg Subtype.val ((cNeg A B).apply_symm_apply x).symm
  change (cLaurent A B) (negProjector A B ((cLaurent A B).symm x.val)) =
    ((cNeg A B) (negPolyIn A B (negPolyOut A B v))).val
  rw [hv, LinearEquiv.symm_apply_apply, restrict_negProj]
  exact (actualPolynomialLaurentChartCoordinates_restrict false _).symm

private abbrev lTransition : (J A B →₀ LaurentPolynomial R) ≃ₗ[LaurentPolynomial R]
    (J A B →₀ LaurentPolynomial R) :=
  (lE A B).trans ((actualTwoProjectiveCharts_stabilizedTransition
    A.overlapInclusion A.overlapProjection B.overlapInclusion B.overlapProjection
    A.overlapSplit B.overlapSplit).trans (lE A B).symm)

private abbrev cTransition :=
  actualFreeLaurentTransitionInCoefficients (lTransition A B)

omit [IsScalarTower R (Polynomial R) C] [IsScalarTower R (Polynomial R) D]
  [IsScalarTower R (LaurentPolynomial R) E] in
private theorem lTransition_right (x : E) :
    lTransition A B (negLaurentIn A B x) = posLaurentIn A B x := by
  change (lE A B).symm (actualTwoProjectiveCharts_stabilizedTransition
    A.overlapInclusion A.overlapProjection B.overlapInclusion B.overlapProjection
    A.overlapSplit B.overlapSplit ((lE A B) ((lE A B).symm (0, B.overlapInclusion x)))) = _
  rw [LinearEquiv.apply_symm_apply, actualTwoProjectiveCharts_stabilizedTransition_right]
  rfl

omit [IsScalarTower R (Polynomial R) C] [IsScalarTower R (Polynomial R) D]
  [IsScalarTower R (LaurentPolynomial R) E] in
private theorem lTransition_comm (x : J A B →₀ LaurentPolynomial R) :
    posProjector A B (lTransition A B x) = lTransition A B (negProjector A B x) := by
  let T := actualTwoProjectiveCharts_stabilizedTransition
    A.overlapInclusion A.overlapProjection B.overlapInclusion B.overlapProjection
    A.overlapSplit B.overlapSplit
  let P₀ := actualTwoProjectiveCharts_leftProjector A.overlapInclusion A.overlapProjection
    (B := Fin B.n →₀ LaurentPolynomial R)
  let P₁ := actualTwoProjectiveCharts_rightProjector B.overlapInclusion B.overlapProjection
    (A := Fin A.n →₀ LaurentPolynomial R)
  have h := (actualTwoProjectiveCharts_stabilizedTransition_projectors
    A.overlapInclusion A.overlapProjection B.overlapInclusion B.overlapProjection
    A.overlapSplit B.overlapSplit).2.2
  have hc : P₀ (T ((lE A B) x)) = T (P₁ ((lE A B) x)) :=
    LinearMap.congr_fun h ((lE A B) x)
  change (lE A B).symm (P₀ ((lE A B) ((lE A B).symm (T ((lE A B) x))))) =
    (lE A B).symm (T ((lE A B) ((lE A B).symm (P₁ ((lE A B) x)))))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hc]

omit [IsScalarTower R (Polynomial R) C] [IsScalarTower R (Polynomial R) D]
  [IsScalarTower R (LaurentPolynomial R) E] in
private theorem cTransition_comm :
    (cP A B).comp (cTransition A B).toLinearMap =
      (cTransition A B).toLinearMap.comp (cQ A B) := by
  apply LinearMap.ext
  intro x
  let c := cLaurent A B
  let u := lTransition A B
  change c (posProjector A B (c.symm (c (u (c.symm x))))) =
    c (u (c.symm (c (negProjector A B (c.symm x)))))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, lTransition_comm]

omit [IsScalarTower R (Polynomial R) C] [IsScalarTower R (Polynomial R) D] in
private theorem cP_sq : (cP A B).comp (cP A B) = cP A B := by
  apply LinearMap.ext
  intro x
  change cOverlapIn A B (cOverlapOut A B (cOverlapIn A B (cOverlapOut A B x))) = _
  rw [cOverlap_split]
  rfl

omit [IsScalarTower R (Polynomial R) C] [IsScalarTower R (Polynomial R) D]
  [IsScalarTower R (LaurentPolynomial R) E] in
private theorem cQ_sq : (cQ A B).comp (cQ A B) = cQ A B := by
  apply LinearMap.ext
  intro x
  let c := cLaurent A B
  change c (negProjector A B (c.symm (c (negProjector A B (c.symm x))))) = _
  rw [LinearEquiv.symm_apply_apply]
  let w := c.symm x
  have he : negLaurentOut A B (negLaurentIn A B (negLaurentOut A B w)) =
      negLaurentOut A B w := by
    change B.overlapProjection ((lE A B) ((lE A B).symm
      (0, B.overlapInclusion (negLaurentOut A B w)))).2 = _
    rw [LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun B.overlapSplit (negLaurentOut A B w)
  exact congrArg (fun z => c (negLaurentIn A B z)) he

private theorem coeffDifference_read (x : C × D) :
    actualTwoOpenSupportedDifference (U (J A B)) (V (J A B)) (cTransition A B)
      (cPosIn A B x.1, cNegIn A B x.2) =
    cOverlapIn A B (-r₀ x.1 + r₁ x.2) := by
  change -(cPosIn A B x.1).val + (cTransition A B) (cNegIn A B x.2).val = _
  rw [map_add, map_neg]
  have h₀ : (cPosIn A B x.1).val = cOverlapIn A B (r₀ x.1) :=
    (actualPolynomialLaurentChartCoordinates_restrict true _).trans
      (congrArg (cLaurent A B) (restrict_posIn A B x.1).symm)
  have h₁ : (cNegIn A B x.2).val = (cLaurent A B) (negLaurentIn A B (r₁ x.2)) :=
    (actualPolynomialLaurentChartCoordinates_restrict false _).trans
      (congrArg (cLaurent A B) (restrict_negIn A B x.2).symm)
  rw [h₀, h₁]
  congr 1
  let c := cLaurent A B
  change c (lTransition A B (c.symm (c (negLaurentIn A B (r₁ x.2))))) =
    c (posLaurentIn A B (r₁ x.2))
  rw [LinearEquiv.symm_apply_apply, lTransition_right]

set_option maxHeartbeats 950000 in
-- Identify both terms of the original difference with exact projector images.
/-- The two original polynomial chart restrictions have an actual
finite projective two-term model and a split identity summand. -/
theorem actualLaurentSplitChartDifference_finiteProjectiveModel
    (A : ActualLaurentChartSplit true r₀) (B : ActualLaurentChartSplit false r₁) :
    ∃ (T C₀ D₀ : ModuleCat.{0} R) (d : C₀ →ₗ[R] D₀)
      (e₀ : (C × D) ≃ₗ[R] (T × C₀)) (e₁ : E ≃ₗ[R] (T × D₀)),
      Module.Finite R C₀ ∧ Module.Projective R C₀ ∧ Module.Finite R D₀ ∧
      Module.Projective R D₀ ∧ ∀ x,
        e₁ ((-r₀).coprod r₁ x) =
          ((LinearMap.id : T →ₗ[R] T).prodMap d) (e₀ x) := by
  let W := ((cP A B).restrict (cP_mapsTo A B)).prodMap ((cQ A B).restrict (cQ_mapsTo A B))
  let P := cP A B
  let Q := cQ A B
  let u := cTransition A B
  let i := (cPosIn A B).prodMap (cNegIn A B)
  let s := (cPosOut A B).prodMap (cNegOut A B)
  have hW : W = i.comp s := by
    dsimp only [W, i, s]
    rw [cP_restrict, cQ_restrict, LinearMap.prodMap_comp]
  let q₀ := splitRangeEquiv i s (fun x =>
    Prod.ext (cPos_split A B x.1) (cNeg_split A B x.2)) W hW
  let q₁ := splitRangeEquiv (cOverlapIn A B) (cOverlapOut A B) (cOverlap_split A B) P rfl
  have hComm := cTransition_comm A B
  obtain ⟨T, C₀, D₀, hTg, hCg, hDg, hTm, hCm, hDm, hC₀, hCp, hD₀, hDp, d, e₀, e₁, hd⟩ :=
    actualLaurentProjectiveTwoOpenDifference_finiteProjectiveModel P Q u
      (cP_mapsTo A B) (cQ_mapsTo A B) hComm
      (actualFreeLaurentTransition_shifts (lTransition A B))
      (actualFreeLaurentEndomorphismInCoefficients_shift (negProjector A B))
      (cP_sq A B) (cQ_sq A B)
  let : AddCommGroup T := hTg
  let : AddCommGroup C₀ := hCg
  let : AddCommGroup D₀ := hDg
  let : Module R T := hTm
  let : Module R C₀ := hCm
  let : Module R D₀ := hDm
  refine ⟨ModuleCat.of R T, ModuleCat.of R C₀, ModuleCat.of R D₀, d, q₀.trans e₀,
    q₁.trans e₁, hC₀, hCp, hD₀, hDp, ?_⟩
  intro x
  change e₁ (q₁ ((-r₀).coprod r₁ x)) = (LinearMap.id.prodMap d) (e₀ (q₀ x))
  rw [← hd]
  apply congrArg e₁
  apply Subtype.ext
  exact (coeffDifference_read A B x).symm

end WP.AlgebraicGeometry
