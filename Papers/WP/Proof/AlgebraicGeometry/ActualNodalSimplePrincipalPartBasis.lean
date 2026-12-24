import Papers.WP.Proof.AlgebraicGeometry.ActualNodalReducedProjectionFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectionSimplePoleOverlap

/-! Simple principal-part representatives of a basis of the original curve's H¹. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {g : ℕ} (q : X ⟶ Spec (CommRingCat.of K))
  (P : PrestableFieldFibre q g)

include P in
/-- Select exactly g simple principal-part classes, using the actual native
dimension and the original finite projection. -/
theorem exists_actualProjectionSimplePoleBasis (f : X ⟶ projectiveLine K) [IsFinite f]
    {G : Set K} (hG : G.Infinite) :
    ∃ b : Basis (Fin g) K (nativeStructureCohomology q 1),
      ∀ i, b i ∈ actualProjectionOverlapNativeClass q f ''
        actualProjectionSimplePoleOverlaps q f G := by
  classical
  let : Module.Finite K (nativeStructureCohomology q 1) := P.finiteH1
  have h := (actualProjectionSimplePoleClasses_span_top q f hG).ge
  let b := Basis.ofSpan h
  let := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  let e := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans P.genus)
  refine ⟨b.reindex e, fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact Basis.ofSpan_subset h ⟨e.symm i, rfl⟩

include P in
/-- On a reduced nodal field fibre one finite flat projection provides a basis
whose simple poles all lie in reduced smooth fibres avoiding the given finite set. -/
theorem exists_actualNodalCurve_simplePrincipalPartBasis
    [IsAlgClosed K] [CharZero K] [IsReduced X] [LocallyOfFinitePresentation q]
    (T : Set X) (hT : T.Finite) :
    ∃ (f : X ⟶ projectiveLine K) (hf : IsFinite f),
      letI := hf
      f ≫ lineStructureMorphism K = q ∧ Flat f ∧ ∃ (G : Set K) (d : ℕ), G.Infinite ∧ 0 < d ∧
      (∀ a ∈ G, IsReduced (pullback f (affinePoint K a)) ∧
        (∀ y, (pullback.snd f (affinePoint K a)).finrank y = d) ∧
        Set.range (pullback.fst f (affinePoint K a)) ⊆ (q.smoothLocus : Set X) \ T) ∧
      ∃ b : Basis (Fin g) K (nativeStructureCohomology q 1),
        ∀ i, b i ∈ actualProjectionOverlapNativeClass q f ''
          actualProjectionSimplePoleOverlaps q f G := by
  obtain ⟨f, hf, hfin, hflat, d, hd, bad, hb, good⟩ :=
    exists_actualNodalCurve_finiteFlatProjection_reduced_affineFibres q P T hT
  let : IsFinite f := hfin
  let G := Set.univ \ bad
  have hG : G.Infinite := Set.infinite_univ.sdiff hb
  exact ⟨f, hfin, hf, hflat, G, d, hG, hd, fun a ha => good a ha.2,
    exists_actualProjectionSimplePoleBasis q P f hG⟩

end WP.AlgebraicGeometry.MarkedCurves
