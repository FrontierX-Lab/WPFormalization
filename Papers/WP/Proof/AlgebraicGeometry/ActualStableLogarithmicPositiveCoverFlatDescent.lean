import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePositiveAffineCoverFlatDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFibreSectionLiftTransport

/-! The actual stable logarithmic positive cover descends under a
surjective flat scalar change even with independently chosen finite frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

section Affine

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))] [IsLocallyNoetherian (Spec (CommRingCat.of K))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev C {A : Type} [CommRing A] [IsLocallyNoetherian (Spec (CommRingCat.of A))]
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n) :=
  actualStableLogarithmicFiniteFrames E

private abbrev O {A : Type} [CommRing A] [IsLocallyNoetherian (Spec (CommRingCat.of A))]
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n) (i : Fin (C E).size) :=
  ((C E).opens i).val

private abbrev u {X : Scheme.{0}} {M : X.Modules} {ι : Type} (P : ι → X.Opens)
    (G : ∀ i, M.over (P i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (P i)))
    (i j : ι) : Γ(X, P i ⊓ P j) := actualOpenFrameTransition P G i j

omit [Algebra R K] in
/-- An affine positive cover in the native frames of an actual changed
stable family is also a cover in the literal inherited original frames. -/
theorem actualStableLogarithmicFiniteFrameProj_inheritedAffinePositiveCover
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (hChanged : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover
      (cartesianStableFamily F b)) :
    let q := F.prestable.projection
    let f := pullback.fst q b
    let U := fun i => f ⁻¹ᵁ O F i
    let w := actualZariskiGluedLine_restrictTransition (O F) (u (O F) (C F).frame) f
    ∀ y : ↥(pullback q b : Scheme.{0}),
      ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections U w d),
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing U w s) ∧
          y ∈ actualZariskiLinePowerSections_nonvanishing U w s := by
  let q := F.prestable.projection
  let E := cartesianStableFamily F b
  let f := pullback.fst q b
  dsimp only
  intro y
  obtain ⟨d, hd, s, hs, hy⟩ := hChanged y
  let e := actualStableCanonicalLogarithmicLine_baseChangeIso F b
  let U := fun i => f ⁻¹ᵁ O F i
  let G := actualRankOneFrame_pullback (O F) (C F).frame f e (C F).covers
  have hU : iSup U = ⊤ := f.iSup_preimage_eq_top (C F).covers
  let t := actualRankOnePowerSections_isoOfSheafIso (O E) (C E).frame U G
    (Iso.refl _) (C E).covers hU d s
  have hOpen : actualZariskiLinePowerSections_nonvanishing U (u U G) t =
      actualStableLogarithmicFiniteNonvanishing E s :=
    actualRankOnePowerSections_isoOfSheafIso_nonvanishing (O E) (C E).frame U G
      (Iso.refl _) (C E).covers hU s
  have hCoeff : u U G = actualZariskiGluedLine_restrictTransition (O F) (u (O F) (C F).frame) f :=
    actualRankOneFrame_pullback_transition (O F) (C F).frame f e (C F).covers
  obtain ⟨a, ha⟩ := actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq U hCoeff t
  let w := actualZariskiGluedLine_restrictTransition (O F) (u (O F) (C F).frame) f
  refine ⟨d, hd, a, ?_⟩
  change IsAffineOpen (actualZariskiLinePowerSections_nonvanishing U w a) ∧
    y ∈ actualZariskiLinePowerSections_nonvanishing U w a
  rw [show actualZariskiLinePowerSections_nonvanishing U w a = _ from ha, hOpen]
  exact ⟨hs, hy⟩

/-- Under surjective flat affine scalar extension, an affine positive
cover for the actual changed stable logarithmic line descends to its original line. -/
theorem actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_surjectiveFlatBaseChange
    [Module.Flat R K]
    (hBase : Function.Surjective (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (hChanged : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover
      (cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap R K))))) :
    actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let q := F.prestable.projection
  let f := pullback.fst q b
  let : IsProper q := F.prestable.proper
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := hBase (q x)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    exact ⟨z, hz⟩
  apply actualRankOneSectionProj_affinePositiveCover_of_surjectiveFlatBaseChange
    (IsPullback.of_hasPullback q b) (O F) (C F).frame (C F).covers
    (fun i => ((C F).opens i).property) hf
  exact actualStableLogarithmicFiniteFrameProj_inheritedAffinePositiveCover F b hChanged

end Affine

section Field

variable {R K : Type} [Field R] [Field K] [Algebra R K]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

/-- A stable logarithmic affine positive cover over any extension field,
in particular an algebraic closure of the original field, descends to the field. -/
theorem actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_fieldExtension
    (hChanged : actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover
      (cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap R K))))) :
    actualStableLogarithmicFiniteFrameProj_hasAffinePositiveCover F :=
  actualStableLogarithmicFiniteFrameProj_affinePositiveCover_of_surjectiveFlatBaseChange F
    (fun x => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ x⟩) hChanged

end Field

end WP.AlgebraicGeometry.MarkedCurves
