import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetVanishes

/-! The contraction on the fresh mark has the same scaling as on the retained mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

attribute [local instance] PointedPrestableFamily.proper

variable {R : Type} [CommRing R] [Algebra ℂ R]
    {E : StableMarkedCurveFamily (aff R) g n} {t : Fin n}
    {a : aff R ⟶ E.prestable.curve} (L : Collision E t a)

open Polynomial

theorem scale_translate (d : R) :
    scaleMap d ≫ (SepTree.translate d).hom = (SepTree.translate (1 : R)).hom ≫ scaleMap d := by
  let f : R[X] →ₐ[R] R[X] :=
    aeval (C (BaseChange.scalarValue ℂ R (parameter d)) * Polynomial.X)
  let m := CommRingCat.ofHom f.toRingHom
  let n (a : R) := CommRingCat.ofHom (algEquivAevalXAddC a).toRingEquiv.toRingHom
  change Spec.map m ≫ Spec.map (n d) = Spec.map (n 1) ≫ Spec.map m
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change f (algEquivAevalXAddC d (C r)) = algEquivAevalXAddC (1 : R) (f (C r))
    exact (congrArg f ((algEquivAevalXAddC d).commutes r)).trans
      ((f.commutes r).trans ((congrArg (algEquivAevalXAddC (1 : R))
        (f.commutes r)).trans ((algEquivAevalXAddC (1 : R)).commutes r)).symm)
  change f (algEquivAevalXAddC d Polynomial.X) = algEquivAevalXAddC (1 : R) (f Polynomial.X)
  have h : BaseChange.scalarValue ℂ R (parameter d) = d := Polynomial.eval₂_X _ _
  simp [f,h,algEquivAevalXAddC_apply,mul_add]

set_option maxHeartbeats 680000 in
-- The two translated sections use the conormal isomorphisms of affine line automorphisms.
theorem translated_test [IsLocallyNoetherian (aff R)] (d : R) {T : Scheme.{0}}
    (x : T ⟶ aff R) (e : value (1 : R) ≫ scaleMap d = value d)
    (h : Vanishes x e) : x ≫ value d = x ≫ value (0 : R) := by
  have hz : value (0 : R) ≫ scaleMap d = value (0 : R) :=
    (scale_zero d).trans (Category.id_comp _)
  have he (a : R) : value (0 : R) ≫ (SepTree.translate a).hom = value a := by
    rw [translate_value, zero_add]
  let _ : LocallyOfFiniteType (axis R) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (show (algebraMap R R[X]).FiniteType from RingHom.finiteType_algebraMap.mpr inferInstance)
  let _ := LocallyOfFiniteType.isLocallyNoetherian (axis R)
  have hv := (same_base x hz e (SepTree.translate d).hom (SepTree.translate 1).hom (he d) (he 1)
    (scale_translate d) (open_iso _ (value_base d) _ _ (he d))
    (open_iso _ (value_base (1 : R)) _ _ (he 1))).mpr h
  exact scale_test d x hv

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
