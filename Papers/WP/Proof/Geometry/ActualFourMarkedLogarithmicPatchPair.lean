import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicLinearSections
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNodeIdeal

/-! Two complementary residue sections on each original four-marked
parameter patch. Their common zeros in the Z charts use the actual conic
coordinates and the actual localized collision equation. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry Polynomial
open WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole
open WP.Geometry.OriginalMarkedLogExt
open scoped Polynomial.Bivariate

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

/-- The local linear homogeneous forms for the two complementary choices of
ordered residues, in the original parameter charts. -/
def complementaryLogPatchForms (i : Fin 3) (b : Bool) : Fin 3 → markedBaseRing K :=
  let t := markedParameter K
  if b then ![![0, 1, -t], ![0, 1, -1], ![0, 0, 1 - t]] i
  else ![![-1, 0, t], ![-1, 0, 1], ![-1, -1, t + 1]] i

/-- The two specified whole sections of the original logarithmic Ext line
on an original parameter patch. -/
def complementaryLogPatchSection (i : Fin 3) (b : Bool) :
    SheafOfModules.unit (originalFamily K).ringCatSheaf ⟶ logExt K :=
  (exists_markedLogLinearSection K (complementaryLogPatchForms K i b)).choose

theorem complementaryLogPatchSection_over (i : Fin 3) (b : Bool) (j : Fin 3) :
    (complementaryLogPatchSection K i b).over (familyChart K j) =
      markedLogLinearCoefficient K (complementaryLogPatchForms K i b) j •
        (logOverFrame K j).inv :=
  (exists_markedLogLinearSection K (complementaryLogPatchForms K i b)).choose_spec j

/-- The original ideal-frame generator on Z has the sign fixed in the
original quadratic presentation. -/
theorem markedLogCartierEquation_native_Z :
    let equation : markedZRing K := -(zCoordinate K 0 - 1) * (zCoordinate K 1 - 1)
    (Scheme.ΓSpecIso (nativeRing K 2)).hom
      ((nativeSectionsIso K 2).hom (familyQuadraticSection K 2)) = equation := by
  dsimp only
  rw [nativeSectionsIso_equation]
  let e := Scheme.ΓSpecIso (CommRingCat.of (markedZRing K))
  change e.hom (e.inv (algebraMap K[X][Y] (markedZRing K) (zNumerator K))) = _
  have h := CategoryTheory.ConcreteCategory.congr_hom e.inv_hom_id
    (algebraMap K[X][Y] (markedZRing K) (zNumerator K))
  change e.hom (e.inv (algebraMap K[X][Y] (markedZRing K) (zNumerator K))) = _ at h
  rw [h, zNumerator_factor]
  change algebraMap K[X][Y] (markedZRing K)
    (-(NodeAlgebra.innerX K - 1) * (NodeAlgebra.outerY K - 1)) =
      -(algebraMap K[X][Y] (markedZRing K) (NodeAlgebra.innerX K) - 1) *
        (algebraMap K[X][Y] (markedZRing K) (NodeAlgebra.outerY K) - 1)
  simp only [map_mul, map_neg, map_sub, map_one]

/-- The actual native coefficients specialized to the Z chart. -/
theorem markedLogLinearCoefficient_native_Z (A : Fin 3 → markedBaseRing K) :
    (Scheme.ΓSpecIso (nativeRing K 2)).hom
      ((nativeSectionsIso K 2).hom (markedLogLinearCoefficient K A 2)) =
      zGround K (A 0) * zCoordinate K 0 + zGround K (A 1) * zCoordinate K 1 +
        zGround K (A 2) := by
  rw [markedLogLinearCoefficient_native, Fin.sum_univ_three]
  change zGround K (A 0) * zCoordinate K 0 + zGround K (A 1) * zCoordinate K 1 +
    zGround K (A 2) * 1 = _
  rw [mul_one]

/-- The two original sections have these exact coefficients on each
actual Z chart, with no change of the conic or its base. -/
theorem complementaryLogPatchForms_native_Z (i : Fin 3) (b : Bool) :
    (Scheme.ΓSpecIso (nativeRing K 2)).hom
      ((nativeSectionsIso K 2).hom (markedLogLinearCoefficient K
        (complementaryLogPatchForms K i b) 2)) =
      (let x := zCoordinate K 0
        let y := zCoordinate K 1
        if b then ![y * (1 - x), y - 1, 1 - x * y] i
        else ![x * (y - 1), 1 - x, x * y + 1 - x - y] i) := by
  rw [markedLogLinearCoefficient_native_Z]
  fin_cases i <;> cases b <;>
    simp [complementaryLogPatchForms, zGround_parameter] <;> ring

/-- The common zero ideal in the other two parameter charts is the unit
ideal. Their original collision element is inverted. -/
theorem complementaryLogPatchForms_span_Z (i : Fin 3) :
    let readout (b : Bool) := (Scheme.ΓSpecIso (nativeRing K 2)).hom
      ((nativeSectionsIso K 2).hom (markedLogLinearCoefficient K
        (complementaryLogPatchForms K i b) 2))
    Ideal.span {readout false, readout true} =
      if i = 0 then Ideal.span {zCoordinate K 0, zCoordinate K 1} else ⊤ := by
  let x := zCoordinate K 0
  let y := zCoordinate K 1
  have hUnit : IsUnit (x * y - 1) := by
    have h := (markedParameter_sub_one_unit K).map (zGround K)
    rwa [map_sub, map_one, zGround_parameter] at h
  dsimp only
  rw [complementaryLogPatchForms_native_Z, complementaryLogPatchForms_native_Z]
  fin_cases i
  · change Ideal.span {complementaryLogCoefficient K false, complementaryLogCoefficient K true} =
      Ideal.span {zCoordinate K 0, zCoordinate K 1}
    exact complementaryLogCoefficients_span K
  · change Ideal.span {1 - x, y - 1} = ⊤
    let I : Ideal (markedZRing K) := Ideal.span {1 - x, y - 1}
    have hx : 1 - x ∈ I := Ideal.subset_span (Set.mem_insert _ _)
    have hy : y - 1 ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    apply I.eq_top_of_isUnit_mem _ hUnit
    rw [show x * y - 1 = (y - 1) - y * (1 - x) by ring]
    exact I.sub_mem hy (I.mul_mem_left y hx)
  · change Ideal.span {x * y + 1 - x - y, 1 - x * y} = ⊤
    let I : Ideal (markedZRing K) := Ideal.span {x * y + 1 - x - y, 1 - x * y}
    have h := hUnit.neg
    rw [neg_sub] at h
    exact I.eq_top_of_isUnit_mem
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) h

end WP.Geometry.GlobalConormal
