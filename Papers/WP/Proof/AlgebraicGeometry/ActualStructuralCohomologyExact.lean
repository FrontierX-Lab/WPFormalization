import Papers.WP.Proof.Geometry.ActualPointedPrestableConicBaseChange
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-! Exactness of global sections with the actual structural sheaf as
kernel, using the original structure-sheaf H¹ of a curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.ProjectiveH1

open AffineH1 CurveGenus

universe u
variable {X : Scheme.{u}} {I Q : AdditiveSheaves X}
variable (i : structureAb X ⟶ I) (p : I ⟶ Q) (w : i ≫ p = 0)

/-- Exactness in degree zero for the actual additive structural kernel. -/
theorem actualStructuralCohomology_globalSections_exact
    (hS : (ShortComplex.mk i p w).ShortExact) :
    Function.Exact (i.hom.app (op ⊤)) (p.hom.app (op ⊤)) := by
  let := structureHasExt X
  let E (F : AdditiveSheaves X) := Sheaf.H.equiv₀ F isTerminalTop
  intro y
  constructor
  · intro hy
    have hLift : Sheaf.H.map p 0 ((E I).symm y) = 0 := by
      change Sheaf.H.map p 0 ((Sheaf.H.equiv₀ I isTerminalTop).symm y) = 0
      rw [Sheaf.H.equiv₀_symm_naturality, hy, map_zero]
    obtain ⟨x, hx⟩ := Sheaf.H.longSequence_exact₂ hS _ hLift
    refine ⟨E (structureAb X) x, ?_⟩
    change i.hom.app (op ⊤) (Sheaf.H.equiv₀ (structureAb X) isTerminalTop x) = y
    rw [Sheaf.H.equiv₀_naturality, hx, AddEquiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    have hw := NatTrans.congr_app (congrArg (fun f : structureAb X ⟶ Q => f.hom) w) (op ⊤)
    exact congrArg (fun f => f x) hw

/-- A short exact sequence with the original structural kernel is
surjective on global sections when the actual structural H¹ vanishes. -/
theorem actualStructuralH1Zero_globalSections_surjective
    (hS : (ShortComplex.mk i p w).ShortExact) {K : Type u} [Field K]
    (q : X ⟶ Spec (CommRingCat.of K)) (hZero : Subsingleton (nativeStructureCohomology q 1)) :
    Function.Surjective (p.hom.app (op ⊤)) := by
  let := structureHasExt X
  intro y
  apply Sheaf.H.longSequence_equiv₀_exact₃ hS isTerminalTop y
  exact @Subsingleton.elim ((structureAb X).H 1) hZero _ _

/-- The finite cohomology witness of the actual genus-zero fibre supplies
the vanishing required for the structural global-section sequence. -/
theorem actualGenusZero_globalSections_surjective {Y : Scheme.{0}}
    {I' Q' : AdditiveSheaves Y} (i' : structureAb Y ⟶ I') (p' : I' ⟶ Q')
    (w' : i' ≫ p' = 0) (hS : (ShortComplex.mk i' p' w').ShortExact)
    {K : Type} [Field K] (q : Y ⟶ Spec (CommRingCat.of K))
    (h : WP.Geometry.Prestable.PrestableFieldFibre q 0) :
    Function.Surjective (p'.hom.app (op ⊤)) := by
  let := h.finiteH1
  have hZero : Subsingleton (nativeStructureCohomology q 1) :=
    Module.finrank_zero_iff.mp h.genus
  exact actualStructuralH1Zero_globalSections_surjective i' p' w' hS q hZero

end WP.AlgebraicGeometry.ProjectiveH1
