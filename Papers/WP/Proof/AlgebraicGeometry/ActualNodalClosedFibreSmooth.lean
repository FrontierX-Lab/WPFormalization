import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodalOpen

/-! Smoothness detected on the closed field-valued fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

theorem closed_smooth {K : Type} [Field K] {S X : Scheme.{0}}
    (p : X ⟶ S) [Flat p] [LocallyOfFinitePresentation p] (b : pt K ⟶ S)
    [IsClosedImmersion b] (z : ↥(pullback b p))
    (hs : SmoothAt (pullback.fst b p) z) : pullback.snd b p z ∈ p.smoothLocus := by
  let s := b (closedPoint K)
  let a := Spec.map (S.descResidueField (Scheme.stalkClosedPointTo b))
  have ha : a ≫ S.fromSpecResidueField s = b := (Scheme.SpecToEquivOfField K S).left_inv b
  let : IsClosedImmersion (a ≫ S.fromSpecResidueField s) := by rw [ha];infer_instance
  let : IsClosedImmersion a := IsClosedImmersion.of_comp _ (S.fromSpecResidueField s)
  let : Surjective a := ⟨fun x => ⟨closedPoint K,Subsingleton.elim _ _⟩⟩
  let : IsIso a := isIso_of_isClosedImmersion_of_surjective a
  have H : IsPullback (pullback.snd b p) (pullback.fst b p ≫ a) p
      (S.fromSpecResidueField s) :=
    (IsPullback.of_hasPullback b p).flip.of_iso (Iso.refl _) (Iso.refl _) (asIso a)
      (Iso.refl _) (by simp) (by simp) (by simp) (by
        rw [Iso.refl_hom,Category.comp_id]; exact ha.symm)
  let v : pullback b p ≅ p.fiber s := H.isoPullback
  let q := p.fiberToSpecResidueField s
  let : LocallyOfFinitePresentation q :=
    MorphismProperty.pullback_snd p (S.fromSpecResidueField s) inferInstance
  obtain ⟨U,j,_,u,hu,_⟩ := hs
  let : Smooth (j ≫ pullback.fst b p) := SmoothOfRelativeDimension.smooth 1 _
  let : Smooth ((j ≫ v.hom) ≫ q) := by
    rw [Category.assoc,show v.hom ≫ q = pullback.fst b p ≫ a from H.isoPullback_hom_snd,
      ← Category.assoc]
    infer_instance
  have hz : v.hom z ∈ q.smoothLocus := by
    rw [← hu,← Scheme.Hom.comp_apply,← Scheme.Hom.mem_preimage,
      Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
    trivial
  have h : p.fiberι s (v.hom z) = pullback.snd b p z := by
    rw [← Scheme.Hom.comp_apply]
    exact congrArg (fun f => f z) H.isoPullback_hom_fst
  rw [← h]
  suffices ∀ (s : S) (w : p.fiber s),
      ((p.fiberToSpecResidueField s).stalkMap w).hom.FormallySmooth →
      p.fiberι s w ∈ p.smoothLocus from this s _ hz
  intro s w hz
  generalize hx : p.fiberι s w = x
  have hx' : p x = s := by
    rw [← hx,← Scheme.Hom.comp_apply,Scheme.Hom.fiber_fac,Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  subst s
  have he : w = p.asFiber x :=
    (p.fiberι (p x)).isEmbedding.injective (hx.trans (p.fiberι_asFiber x).symm)
  subst w
  exact mem_smoothLocus_of_mem_residue_fibre_smoothLocus p x hz
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
