import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingInheritedReframe
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingBaseChange

/-! The literal original scheme pullback and original frame comparison
on ground-typed affine section rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] {X Y : Scheme.{0}}
  {M : X.Modules} {N : Y.Modules} {ι κ : Type}
  (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  (P : κ → Y.Opens)
  (G : ∀ i, N.over (P i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P i)))
  (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K))
  (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
  (hO : iSup O = ⊤) (hP : iSup P = ⊤)

private abbrev coeff {Z : Scheme.{0}} {J : Type} {L : Z.Modules} (A : J → Z.Opens)
    (B : ∀ i, L.over (A i) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (A i)))
    (i j : J) : Γ(Z, A i ⊓ A j) := actualOpenFrameTransition A B i j

private abbrev source := actualAffineSectionRing q O (coeff O F)
private abbrev target := actualAffineSectionRing p P (coeff P G)

/-- The literal pullback between the original affine section algebras,
computed with their own chosen frame atlases and actual scheme maps. -/
def actualRankOneSectionRing_groundPullbackToFrames : source O F q →+* target P G p :=
  actualRankOneSectionRing_pullbackToFrames O F f b hO P G hP

section SameGround

variable (p' : Y ⟶ Spec (CommRingCat.of R)) [IsIso f] (hf : f ≫ q = p')

/-- The original ground-linear comparison under a total-scheme
isomorphism has the same literal underlying section-ring map. -/
theorem actualRankOneSectionRing_groundIsoOfTotalIso_toRingHom :
    (actualRankOneSectionRing_groundIsoOfTotalIso O F P G q p' f b hO hP hf).toRingEquiv.toRingHom =
      actualRankOneSectionRing_groundPullbackToFrames O F P G q p' f b hO hP :=
  actualRankOneSectionRing_isoOfTotalIso_toRingHom O F f b hO P G hP

end SameGround

section Composition

variable {T : Type} [CommRing T] {Z : Scheme.{0}} {L : Z.Modules} {ν : Type}
  (Q : ν → Z.Opens)
  (J : ∀ i, L.over (Q i) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (Q i)))
  (t : Z ⟶ Spec (CommRingCat.of T)) (g : Z ⟶ Y)
  (c : (Scheme.Modules.pullback g).obj N ≅ L) (hQ : iSup Q = ⊤)

/-- The actual original affine section-ring comparison composes for
arbitrary grounds and the genuine inverse-image comparison of the line. -/
theorem actualRankOneSectionRing_groundPullbackToFrames_comp :
    (actualRankOneSectionRing_groundPullbackToFrames P G Q J p t g c hP hQ).comp
        (actualRankOneSectionRing_groundPullbackToFrames O F P G q p f b hO hP) =
      actualRankOneSectionRing_groundPullbackToFrames O F Q J q t (g ≫ f)
        (((Scheme.Modules.pullbackComp g f).app M).symm ≪≫
          (Scheme.Modules.pullback g).mapIso b ≪≫ c) hO hQ :=
  actualRankOneSectionRing_pullbackToFrames_comp O F f b hO P G hP g c Q J hQ

end Composition

section Flat

variable [Algebra R K] [Module.Flat R K] [QuasiCompact q] [IsSeparated q]
  (H : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))

/-- The actual flat scalar-extension equivalence evaluates pure tensors
by the exact original section-ring pullback, followed by scalar multiplication. -/
theorem actualRankOneSectionRing_flatBaseChangeIntoFrames_tmul_groundPullback
    (k : K) (x : source O F q) :
    actualRankOneSectionRing_flatBaseChangeIntoFrames O F P G p f b hO hP q H (k ⊗ₜ[R] x) =
      k • actualRankOneSectionRing_groundPullbackToFrames O F P G q p f b hO hP x := by
  let η := actualRankOneSectionRing_groundReframePullback O F P G p f b hO hP
  let φ := actualAffineSectionRing_pullback q O (coeff O F) p f H
  have h : actualRankOneSectionRing_groundPullbackToFrames O F P G q p f b hO hP x =
      η (φ x) :=
    DFunLike.congr_fun (actualRankOneSectionRing_pullbackToFrames_eq_reframePullback
      O F f b hO P G hP) x
  exact (actualRankOneSectionRing_flatBaseChangeIntoFrames_tmul O F P G p f b hO hP q H k x).trans
    (congrArg (k • ·) h.symm)

end Flat

end WP.AlgebraicGeometry.MarkedCurves
