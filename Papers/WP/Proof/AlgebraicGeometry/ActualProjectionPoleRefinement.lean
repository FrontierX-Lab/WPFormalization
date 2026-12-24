import Papers.WP.Proof.AlgebraicGeometry.ActualProjectionSimplePoleOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualRefinedTwoOpenOrderedCocycle

/-! Detection of principal-part coefficients on any refinement of both projection charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Module Opposite TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
  (f : X ⟶ projectiveLine K) [IsFinite f] {m : ℕ}

private abbrev O (i : Bool) := f ⁻¹ᵁ (linePolynomialChart K i).opensRange
private abbrev W := O f false ⊓ O f true
private abbrev M := affineGroundStructureModuleSheaf q

variable (U : Fin m → X.Opens) (label : Fin m → Bool) (hU : ∀ i, U i ≤ O f (label i))

private abbrev C := actualFiniteOrderedCechComplex (M q) U
private abbrev B := LinearMap.range ((C q U).d 0 1).hom
private abbrev T := actualRefinedTwoOpenOrderedCocycle (M q) (O f) U label hU

set_option maxHeartbeats 1400000 in
-- Compare the native quotient on two opens with boundaries of a different ordered cover.
/-- Matching the original simple-pole classes on basis vectors, up to actual
coboundaries, suffices for independence on the refined cover. -/
theorem actualProjectionPoleBasis_detects_on_refinement
    (hCover : ∀ i : Bool, (⨆ j : {j // label j = i}, U j.val) = O f i)
    {ι V : Type} [AddCommGroup V] [Module K V] (a : Basis ι K V)
    (b : Basis ι K (nativeStructureCohomology q 1))
    (w : ι → (M q).obj.obj (op (W f)))
    (hw : ∀ i, actualProjectionOverlapNativeClass q f (w i) = b i)
    (t : V →ₗ[K] (C q U).X 1)
    (ht : ∀ i, t (a i) - (T q f U label hU (w i)).val ∈ B q U) :
    ∀ v, t v ∈ B q U → v = 0 := by
  classical
  let l := a.constr K w
  let p : (M q).obj.obj (op (W f)) →ₗ[K] nativeStructureCohomology q 1 :=
    (actualProjectionOverlapQuotientEquivNative q f).toLinearMap.comp
      (LinearMap.range (actualTwoOpenDifference (M q) (O f))).mkQ
  let e := a.equiv b (Equiv.refl ι)
  have hp : p.comp l = e.toLinearMap := by
    apply a.ext
    intro i
    change p (a.constr K w (a i)) = a.equiv b (Equiv.refl ι) (a i)
    rw [Basis.constr_basis, Basis.equiv_apply]
    exact hw i
  let r := (LinearMap.ker ((C q U).d 1 2).hom).subtype.comp (T q f U label hU)
  have hr : (B q U).mkQ.comp t = (B q U).mkQ.comp (r.comp l) := by
    apply a.ext
    intro i
    change Submodule.Quotient.mk (p := B q U) (t (a i)) =
      Submodule.Quotient.mk (p := B q U) (r (a.constr K w (a i)))
    rw [Basis.constr_basis]
    exact (Submodule.Quotient.eq _).mpr (ht i)
  intro v hv
  have hz : r (l v) ∈ B q U := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change ((B q U).mkQ.comp (r.comp l)) v = 0
    rw [← hr]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hv
  have h0 := (actualRefinedTwoOpenOrderedCocycle_mem_boundary_iff
    (M q) (O f) U label hU (l v)).mp hz
  obtain ⟨x, y, hxy⟩ := actualTwoOpenObstructionOnRefinement_zero_lifts
    (M q) (O f) U label hU hCover (l v) h0
  have hmem : l v ∈ LinearMap.range (actualTwoOpenDifference (M q) (O f)) :=
    ⟨(x, y), hxy⟩
  apply e.injective
  change e.toLinearMap v = e.toLinearMap 0
  rw [← hp, map_zero]
  change (actualProjectionOverlapQuotientEquivNative q f) (Submodule.Quotient.mk (l v)) = 0
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]

end WP.AlgebraicGeometry.MarkedCurves
