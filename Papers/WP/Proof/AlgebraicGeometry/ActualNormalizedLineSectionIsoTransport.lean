import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedConductorTwistSectionsFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLinePositiveCoverFromZeroSections

/-! A comparison of the true normalized lines transports their
literal finite section spaces and nonzero sections with a zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf

/-- The actual isomorphism of whole modules preserves the original
ground-linear finite-dimensional global section space. -/
theorem actualGroundGlobalSections_finite_of_moduleIso {K : Type} [Field K]
    {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {L M : X.Modules}
    (e : L ≅ M) [Module.Finite K
      (((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤))] :
    Module.Finite K (((affineGroundModuleSheafFunctor q).obj L).obj.obj (op ⊤)) := by
  let E := (affineGroundModuleSheafFunctor q).mapIso e
  let E' := (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat K)).mapIso E
  let ΓE := (CategoryTheory.evaluation (Opens X)ᵒᵖ (ModuleCat K)).obj (op ⊤) |>.mapIso E'
  let ΓE' : ((affineGroundModuleSheafFunctor q).obj L).obj.obj (op ⊤) ≅
      ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤) := ΓE
  exact Module.Finite.of_injective ΓE'.toLinearEquiv.toLinearMap ΓE'.toLinearEquiv.injective

/-- A nonzero whole original section with an actual rational zero
transports through the genuine module isomorphism. -/
theorem exists_actualUnitSection_rationalZero_of_moduleIso
    {K : Type} [Field K] {X : Scheme.{0}} {L M : X.Modules}
    (e : L ≅ M) (y : Spec (CommRingCat.of K) ⟶ X)
    (s : unit X ⟶ M) (hs : s ≠ 0) (hy : (Scheme.Modules.pullback y).map s = 0) :
    ∃ t : unit X ⟶ L, t ≠ 0 ∧ (Scheme.Modules.pullback y).map t = 0 := by
  refine ⟨s ≫ e.inv, ?_, ?_⟩
  · intro h
    apply hs
    apply (cancel_mono e.inv).mp
    simpa only [zero_comp] using h
  · rw [Functor.map_comp, hy, zero_comp]

end WP.AlgebraicGeometry.MarkedCurves
