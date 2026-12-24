import Papers.WP.Proof.AlgebraicGeometry.ActualGradedProjMapHighPieces
import Papers.WP.Proof.AlgebraicGeometry.ActualHomogeneousLocalizationOfEventuallyBijective
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedBaseNaturality
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! The literal projective spectrum depends only on the sufficiently high graded pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Graded HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B]
    {G : ℕ → Submodule R A} {H : ℕ → Submodule S B} [GradedRing G] [GradedRing H]
    (f : G →+*ᵍ H) (N : ℕ)
    (h : ∀ n, N ≤ n → Function.Bijective
      (fun x : G n => (⟨f x, f.map_mem x.property⟩ : H n)))

private theorem degreeZero_map {d : ℕ} {s : A} (hs : s ∈ G d) :
    (Away.map f s).comp (fromZeroRingHom G _) =
      (fromZeroRingHom H _).comp (mapGradedDegreeZero f) := by
  apply RingHom.ext
  intro x
  change Away.map f s (fromZeroRingHom G _ x) =
    fromZeroRingHom H _ (mapGradedDegreeZero f x)
  have mkZero {C : Type} [CommRing C] {σ : Type} [SetLike σ C] [AddSubgroupClass σ C]
      {Q : ℕ → σ} [GradedRing Q] {c : C} (hc : c ∈ Q d) (v : Q 0) :
      fromZeroRingHom Q (Submonoid.powers c) v = Away.mk Q hc 0 v.val (by simp) := by
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk]
    change Localization.mk (v : C) (1 : Submonoid.powers c) = _
    exact congrArg (Localization.mk (v : C)) (Subtype.ext (pow_zero c).symm)
  rw [mkZero hs, Away.map_mk]
  exact (mkZero (c := f s) (f.map_mem hs) (mapGradedDegreeZero f x)).symm

/-- A graded homomorphism that is bijective in all sufficiently high degrees
induces an isomorphism of the actual projective spectra. -/
theorem gradedProjMapOfHighPieces_isIso :
    IsIso (gradedProjMapOfHighPieces f N (fun n hn => (h n hn).2)) := by
  let C := (Proj.affineOpenCover G).openCover
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms Scheme) C).mpr ?_
  intro t
  let d : ℕ := t.1
  let s : A := t.2
  have hd : 0 < d := t.1.2
  have hs : s ∈ G d := t.2.2
  let F := gradedProjMapOfHighPieces f N (fun n hn => (h n hn).2)
  let j := Proj.awayι G s hs hd
  let i := Proj.awayι H (f s) (f.map_mem hs) hd
  let g := Spec.map (CommRingCat.ofHom (Away.map f s))
  have hCart : IsPullback g i j F := by
    apply IsOpenImmersion.isPullback
    · exact gradedProjMapOfHighPieces_awayι_comp f N (fun n hn => (h n hn).2) hd hs
    · rw [Proj.opensRange_awayι, gradedProjMapOfHighPieces_preimage_basicOpen,
        Proj.opensRange_awayι]
  change (MorphismProperty.isomorphisms Scheme) (pullback.snd F j)
  rw [← hCart.flip.isoPullback_inv_snd,
    MorphismProperty.cancel_left_of_respectsIso (MorphismProperty.isomorphisms Scheme)]
  exact isIso_SpecMap_iff.mpr (homogeneousLocalization_map_bijective_of_eventuallyBijective
    f N h hd hs)

set_option maxRecDepth 4300 in
set_option maxHeartbeats 4100000 in
-- The pulled-back standard cover compares literal degree-zero localization maps.
/-- The actual high-piece Proj map respects the literal degree-zero projection. -/
theorem gradedProjMapOfHighPieces_toSpecZero :
    gradedProjMapOfHighPieces f N (fun d hd => (h d hd).2) ≫ Proj.toSpecZero G =
      Proj.toSpecZero H ≫ Spec.map (CommRingCat.ofHom (mapGradedDegreeZero f)) := by
  let F := gradedProjMapOfHighPieces f N (fun d hd => (h d hd).2)
  let C := (Proj.affineOpenCover G).openCover
  refine Scheme.Cover.hom_ext (C.pullback₁ F) _ _ fun t => ?_
  let d : ℕ := t.1
  let s : A := t.2
  have hd : 0 < d := t.1.2
  have hs : s ∈ G d := t.2.2
  let j := Proj.awayι G s hs hd
  let i := Proj.awayι H (f s) (f.map_mem hs) hd
  let g := Spec.map (CommRingCat.ofHom (Away.map f s))
  have hCart : IsPullback g i j F := by
    apply IsOpenImmersion.isPullback
    · exact gradedProjMapOfHighPieces_awayι_comp f N (fun d hd => (h d hd).2) hd hs
    · rw [Proj.opensRange_awayι, gradedProjMapOfHighPieces_preimage_basicOpen,
        Proj.opensRange_awayι]
  change pullback.fst F j ≫ (F ≫ Proj.toSpecZero G) =
    pullback.fst F j ≫ (Proj.toSpecZero H ≫ Spec.map (CommRingCat.ofHom (mapGradedDegreeZero f)))
  apply (cancel_epi hCart.flip.isoPullback.hom).mp
  simp only [IsPullback.isoPullback_hom_fst_assoc]
  change i ≫ (F ≫ Proj.toSpecZero G) =
    i ≫ (Proj.toSpecZero H ≫ Spec.map (CommRingCat.ofHom (mapGradedDegreeZero f)))
  rw [← Category.assoc i, gradedProjMapOfHighPieces_awayι_comp f N (fun d hd => (h d hd).2) hd hs,
    Category.assoc, Proj.awayι_toSpecZero, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (degreeZero_map f hs))

end WP.AlgebraicGeometry
