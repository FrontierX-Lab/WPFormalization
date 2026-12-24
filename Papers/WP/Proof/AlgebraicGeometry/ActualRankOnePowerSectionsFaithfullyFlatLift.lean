import Papers.WP.Proof.AlgebraicGeometry.ActualGroundGlobalSectionsFaithfullyFlatLift
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso

/-! A faithfully flat lift of sections gives exactly the original power-section lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
  {X Y X' Y' : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of A)}
  {q' : X' ⟶ Spec (CommRingCat.of T)} {p' : Y' ⟶ Spec (CommRingCat.of (A ⊗[R] T))}
  {u : Y ⟶ X} {v : X' ⟶ X} {u' : Y' ⟶ X'}
  (H₀ : IsPullback u p q (Spec.algebraMap R A))
  (H₁ : IsPullback v q' q (Spec.algebraMap R T))
  (H₂ : IsPullback u' p' q' (Spec.algebraMap T (A ⊗[R] T)))
  {L : X.Modules} {ι : Type} (O : ι → X.Opens)
  (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  (d : ℕ)

private abbrev c (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev originalPower := actualZariskiGluedLine O (fun i j => c O F i j ^ d)
private abbrev originalFibre := actualZariskiGluedLine (fun i => u ⁻¹ᵁ O i)
  (fun i j => actualZariskiGluedLine_restrictTransition O (c O F) u i j ^ d)

include H₀ H₁

set_option maxHeartbeats 1400000 in
-- Keep the two sets of actual frames and each original base-change tensor together.
/-- The residue map on the original frame powers is surjective if the ordinary
pullback of the original power admits lifts after faithfully flat scalar extension. -/
theorem actualRankOnePowerSections_pullback_surjective_of_faithfullyFlat_tower
    [Module.FaithfullyFlat R T] [QuasiCompact q] [IsSeparated q] (hO : iSup O = ⊤)
    (hs : Function.Surjective (actualGroundPullbackSection q' p' u' H₂.w
      ((Scheme.Modules.pullback v).obj (originalPower O F d))
      ((Scheme.Modules.pullback u').obj ((Scheme.Modules.pullback v).obj (originalPower O F d)))
      (𝟙 _) ⊤)) :
    Function.Surjective (actualZariskiLinePowerSections_pullback O (c O F) u d) := by
  let M := originalPower O F d
  let N := originalFibre (u := u) O F d
  let : M.IsLocallyFree := actualZariskiLinePower_locallyFree O F hO d
  let W (i : ι) := u ⁻¹ᵁ O i
  let E := actualRankOneFrame_pullback O F u (Iso.refl _) hO
  have hW : iSup W = ⊤ := u.iSup_preimage_eq_top hO
  have ht : (fun i j => (actualOpenFrameTransition W E i j).val) =
      actualZariskiGluedLine_restrictTransition O (c O F) u :=
    actualRankOneFrame_pullback_transition O F u (Iso.refl _) hO
  let : N.IsLocallyFree := by
    dsimp only [N, originalFibre]
    rw [← ht]
    exact actualZariskiLinePower_locallyFree W E hW d
  let e := actualZariskiLinePower_pullbackIso O F u hO d
  let τ := actualGroundPullbackSection q p u H₀.w M N e.hom ⊤
  have hτ : Function.Surjective τ :=
    actualGroundPullbackTopSections_surjective_of_faithfullyFlat_tower M N e H₀ H₁ H₂ hs
  intro s
  obtain ⟨x, hx⟩ := hτ s
  refine ⟨x, ?_⟩
  have he : τ x = actualZariskiLinePowerSections_pullback O (c O F) u d x := by
    apply Subtype.ext
    funext i
    exact actualZariskiLinePower_pullbackIso_adjoint_coefficient O F u hO d x i
  exact he.symm.trans hx

end WP.AlgebraicGeometry.MarkedCurves
