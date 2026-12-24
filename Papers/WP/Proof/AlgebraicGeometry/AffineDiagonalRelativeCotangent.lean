import Papers.WP.Proof.AlgebraicGeometry.AffineSectionConormalAssociated
import Papers.WP.Proof.Geometry.ActualGlobalConormalBaseChangeIso
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalSmoothMark

/-! The actual affine relative diagonal has conormal equal to relative Kähler differentials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct KaehlerDifferential
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]

/-- The conormal of the actual scheme diagonal of the affine chart is the
associated sheaf of the original relative Kähler differentials. -/
def affineDiagonalRelativeCotangentIso :
    conormal (pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap R A)))) ≅
      tilde (ModuleCat.of A Ω[A⁄R]) := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let e := pullbackSpecIso R A A
  let σ := pullback.diagonal p
  let ε : A ⊗[R] A →ₐ[A] A := Algebra.TensorProduct.lmul'' R
  let τ := Spec.map (CommRingCat.ofHom ε.toRingHom)
  have hδ : σ = τ ≫ e.inv := diagonal_SpecMap R A
  have hσ : IsClosedImmersion σ := inferInstanceAs (IsClosedImmersion (pullback.diagonal p))
  have hτ : IsClosedImmersion τ :=
    IsClosedImmersion.spec_of_surjective _ (fun a => ⟨algebraMap A _ a, ε.commutes a⟩)
  have h : τ ≫ e.inv = 𝟙 _ ≫ σ := hδ.symm.trans (Category.id_comp _).symm
  have hp : IsPullback τ (𝟙 _) e.inv σ := IsPullback.of_vert_isIso ⟨h⟩
  let c := conormalMap σ τ e.inv (𝟙 _) h
  have hc : IsIso c := BaseChange.openConormalMap_isIso σ τ e.inv (𝟙 _) h hp
  exact ((Scheme.Modules.pullbackId _).app (conormal σ)).symm ≪≫
    @asIso _ _ _ _ c hc ≪≫ affineSectionConormalAssociatedIso ε

/-- On an actual affine open of a separated scheme morphism, the relative
diagonal conormal restricts canonically to the associated Kähler sheaf. -/
def relativeDiagonalCotangent_affineRestrictionIso {X S : Scheme.{0}}
    (p : X ⟶ S) [IsSeparated p]
    (v : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion v]
    (u : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion u]
    (h : v ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ u) :
    (Scheme.Modules.pullback v).obj (conormal (pullback.diagonal p)) ≅
      tilde (ModuleCat.of A Ω[A⁄R]) := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let j := pullback.map q q p p v v u h.symm h.symm
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (pullback.map q q p p v v u h.symm h.symm))
  have hf : j ≫ pullback.fst p p = pullback.fst q q ≫ v := pullback.lift_fst _ _ _
  have hn : j ≫ pullback.snd p p = pullback.snd q q ≫ v := pullback.lift_snd _ _ _
  let σ := pullback.diagonal p
  let τ := pullback.diagonal q
  have hh : τ ≫ j = v ≫ σ := by
    apply pullback.hom_ext
    · change (pullback.diagonal q ≫ j) ≫ pullback.fst p p =
        (v ≫ pullback.diagonal p) ≫ pullback.fst p p
      simp only [Category.assoc, hf, pullback.diagonal_fst,
        pullback.diagonal_fst_assoc, Category.comp_id]
    · change (pullback.diagonal q ≫ j) ≫ pullback.snd p p =
        (v ≫ pullback.diagonal p) ≫ pullback.snd p p
      simp only [Category.assoc, hn, pullback.diagonal_snd, pullback.diagonal_snd_assoc,
        Category.comp_id]
  have hcσ : IsClosedImmersion σ := inferInstanceAs (IsClosedImmersion (pullback.diagonal p))
  have hcτ : IsClosedImmersion τ := inferInstanceAs (IsClosedImmersion (pullback.diagonal q))
  have hcart : IsPullback τ v j σ :=
    BaseChange.sectionChart_isPullback (pullback.snd p p) σ (pullback.diagonal_snd p)
      (pullback.snd q q) τ (pullback.diagonal_snd q) v j hn hh
  let c := conormalMap σ τ j v hh
  have hc : IsIso c := BaseChange.openConormalMap_isIso σ τ j v hh hcart
  exact @asIso _ _ _ _ c hc ≪≫ affineDiagonalRelativeCotangentIso R A

/-- The actual tautological marked line on smooth points of an unpointed
stable family reads as the associated relative differential module
on every compatible affine open chart. -/
def stableUnpointedUniversalSmoothCotangent_affineRestrictionIso {S : Scheme.{0}} {g : ℕ}
    (F : StableMarkedCurveFamily S g 0)
    (v : Spec (CommRingCat.of A) ⟶ StableUnpointedSmoothLocus F) [IsOpenImmersion v]
    (u : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion u]
    (h : v ≫ stableUnpointedSmoothProjection F =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ u) :
    (Scheme.Modules.pullback v).obj
      (markedCotangent (stableUnpointedUniversalSmoothMarkedFamily F) 0) ≅
        tilde (ModuleCat.of A Ω[A⁄R]) := by
  have hp : IsProper F.prestable.projection := F.prestable.proper
  have hs : IsSeparated (stableUnpointedSmoothProjection F) := by
    unfold stableUnpointedSmoothProjection
    infer_instance
  exact (Scheme.Modules.pullback v).mapIso (stableUnpointedUniversalSmoothCotangentIso F) ≪≫
    relativeDiagonalCotangent_affineRestrictionIso R A (stableUnpointedSmoothProjection F) v u h

end WP.AlgebraicGeometry.MarkedCurves
