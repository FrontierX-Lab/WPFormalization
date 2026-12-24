import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjFlatChartGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualRelativeProjRegularOpen

/-! Pointwise flat original projectivization away from a nonprincipal marking ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  (I : X.IdealSheafData) (f : X ⟶ Y) [Flat f]

private abbrev c := actualIdealDualRelativeProj_toBase I

/-- The original contraction admits a flat source chart through every point
outside the original marking support. -/
theorem actualIdealDualRelativeProj_offSupportFlatChartAt
    (x : actualIdealDualRelativeProj I) (h : c I x ∉ (I.support : Set X)) :
    ∃ (Q : Scheme.{0}) (j : Q ⟶ actualIdealDualRelativeProj I) (q : Q),
      j q = x ∧ Flat j ∧ Flat (j ≫ c I ≫ f) := by
  let O : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
  obtain ⟨V, hV, hx, hSub⟩ := exists_isAffineOpen_mem_and_subset (U := O) h
  let U : X.affineOpens := ⟨V, hV⟩
  let a := hV.fromSpec
  let Q := pullback (c I) a
  let j := pullback.fst (c I) a
  let p := pullback.snd (c I) a
  let z := hV.isoSpec.hom ⟨c I x, hx⟩
  have hz : a z = c I x := by
    change a (hV.isoSpec.hom ⟨c I x, hx⟩) = _
    rw [← Scheme.Hom.comp_apply, hV.isoSpec_hom_fromSpec]
    rfl
  have hDisj : Disjoint (I.support : Set X) (U.val : Set X) :=
    Set.disjoint_left.mpr fun _ hLeft hRight => hSub hRight hLeft
  let : IsIso p := actualIdealDualRelativeProj_offSupportChart_isIso I U hDisj
  have hFlat : Flat (p ≫ a ≫ f) := inferInstance
  obtain ⟨q, hq, hj, h⟩ := actualFlatCartesianChart_of_pointLift j p (c I) a f
    (IsPullback.of_hasPullback (c I) a) x z hz hFlat
  exact ⟨Q, j, q, hq, hj, h⟩

/-- The original contraction admits a flat source chart wherever its original
marking ideal is regular principal after a flat affine chart change. -/
theorem actualIdealDualRelativeProj_regularPrincipalFlatChartAt
    (U : X.affineOpens) (T : Type) [CommRing T] [Algebra (Γ(X, U.val)) T]
    [Module.Flat (Γ(X, U.val)) T]
    (r : T) (hR : (I.ideal U).map (algebraMap (Γ(X, U.val)) T) = Ideal.span {r})
    (hr : r ∈ nonZeroDivisorsRight T) (x : actualIdealDualRelativeProj I) (z : Spec (CommRingCat.of T))
    (hz : (Spec.map (CommRingCat.ofHom (algebraMap (Γ(X, U.val)) T)) ≫ U.property.fromSpec) z = c I x) :
    ∃ (Q : Scheme.{0}) (j : Q ⟶ actualIdealDualRelativeProj I) (q : Q),
      j q = x ∧ Flat j ∧ Flat (j ≫ c I ≫ f) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap (Γ(X, U.val)) T)) ≫ U.property.fromSpec
  let : Flat (Spec.map (CommRingCat.ofHom (algebraMap (Γ(X, U.val)) T))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let : Flat a := inferInstanceAs
    (Flat (Spec.map (CommRingCat.ofHom (algebraMap (Γ(X, U.val)) T)) ≫ U.property.fromSpec))
  let Q := pullback (c I) a
  let j := pullback.fst (c I) a
  let p := pullback.snd (c I) a
  let : IsIso p := actualIdealDualRelativeProj_regularPrincipalFlatChart_isIso I U T r hR hr
  have hFlat : Flat (p ≫ a ≫ f) := inferInstance
  obtain ⟨q, hq, hj, h⟩ := actualFlatCartesianChart_of_pointLift j p (c I) a f
    (IsPullback.of_hasPullback (c I) a) x z hz hFlat
  exact ⟨Q, j, q, hq, hj, h⟩

end WP.AlgebraicGeometry.MarkedCurves
