import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundPullback

/-! Structural scalars of the actual affine section ring commute with
literal scheme pullback even when the affine scalar map is not flat. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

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

private theorem affineGroundConstantsTop_map (k : R →+* K)
    (hf : f ≫ q = p ≫ Spec.map (CommRingCat.ofHom k)) :
    affineGroundConstantsTop q ≫ f.appTop =
      CommRingCat.ofHom k ≫ affineGroundConstantsTop p := by
  unfold affineGroundConstantsTop
  rw [Category.assoc, ← Scheme.Hom.comp_appTop, hf, Scheme.Hom.comp_appTop,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

/-- On the structural scalars the actual framed line-section pullback
is precisely the given original affine ring map. -/
theorem actualRankOneSectionRing_groundPullbackToFrames_algebraMap (k : R →+* K)
    (hf : f ≫ q = p ≫ Spec.map (CommRingCat.ofHom k)) (r : R) :
    actualRankOneSectionRing_groundPullbackToFrames O F P G q p f b hO hP
        (algebraMap R (actualAffineSectionRing q O (coeff O F)) r) =
      algebraMap K (actualAffineSectionRing p P (coeff P G)) (k r) := by
  let φ := actualZariskiLineSectionRing_pullback O (coeff O F) f
  let η := actualRankOneSectionRing_groundReframePullback O F P G p f b hO hP
  let O' := fun i => f ⁻¹ᵁ O i
  let u' := actualZariskiGluedLine_restrictTransition O (coeff O F) f
  let a := algebraMap R (actualAffineSectionRing q O (coeff O F)) r
  have hφ : φ a = algebraMap K (actualAffineSectionRing p O' u') (k r) := by
    change φ
      (actualZariskiLineSectionRing_structureMap O (coeff O F) (affineGroundConstantsTop q r)) =
      actualZariskiLineSectionRing_structureMap O' u' (affineGroundConstantsTop p (k r))
    exact (RingHom.congr_fun (actualZariskiLineSectionRing_pullback_structureMap O (coeff O F) f)
      (affineGroundConstantsTop q r)).trans
        (congrArg (actualZariskiLineSectionRing_structureMap O' u')
          (ConcreteCategory.congr_hom (affineGroundConstantsTop_map q p f k hf) r))
  calc
    actualRankOneSectionRing_groundPullbackToFrames O F P G q p f b hO hP a = η (φ a) :=
      DFunLike.congr_fun (actualRankOneSectionRing_pullbackToFrames_eq_reframePullback
        O F f b hO P G hP) a
    _ = η (algebraMap K (actualAffineSectionRing p O' u') (k r)) := congrArg η hφ
    _ = algebraMap K (actualAffineSectionRing p P (coeff P G)) (k r) := η.commutes (k r)

end WP.AlgebraicGeometry.MarkedCurves
