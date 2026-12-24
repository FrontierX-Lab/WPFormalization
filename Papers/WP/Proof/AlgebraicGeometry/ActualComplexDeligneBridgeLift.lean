import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedNodal
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopLift
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPointFibreCount

/-! Maps to the retained curve extend uniquely from the unchanged open. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open Clutch.Contract WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite
open SepTree.Cutting

local notation "k" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

namespace Bridge

variable {Y X Z E : Scheme.{0}} {q : Y ⟶ k} {s : k ⟶ Y} {r : X ⟶ Y} {c : Z ⟶ Y}

def Off (c : Z ⟶ Y) (s : k ⟶ Y) : Prop := ∀ x : Z, c x ∉ Set.range s

def General (c : Z ⟶ Y) (s : k ⟶ Y) : Prop :=
  ∀ x : genericPoints Z, c x.val ∉ Set.range s

set_option backward.isDefEq.respectTransparency false in
-- The sigma cover of a scheme uses its own index type abbreviation.
theorem General.off [IsReduced Z] (h : General c s) :
    Off (actualGenericStalkCoproductMap Z ≫ c) s := by
  intro x
  obtain ⟨y, t, rfl⟩ := (sigmaOpenCover (actualGenericStalkSpec Z)).exists_eq x
  let _ : Field (Z.presheaf.stalk y.val) :=
    (isField_stalk_of_closure_mem_irreducibleComponents Z _ y.property).toField
  let _ : Subsingleton ↥(actualGenericStalkSpec Z y) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField _)
  change (Sigma.ι (actualGenericStalkSpec Z) y ≫ actualGenericStalkCoproductMap Z ≫ c) t ∉ _
  rw [← Category.assoc, actualGenericStalkCoproductMap, Sigma.ι_comp_desc, Scheme.Hom.comp_apply,
    @Subsingleton.elim ↥(actualGenericStalkSpec Z y) inferInstance t
      (IsLocalRing.closedPoint (Z.presheaf.stalk y.val)), Z.fromSpecStalk_closedPoint]
  exact h y

def OntoOff (r : X ⟶ Y) (s : k ⟶ Y) : Prop :=
  ∀ ⦃W : Scheme.{0}⦄ (f : W ⟶ Y), Off f s → ∃ u, u ≫ r = f

theorem ontoOff_of_away [IsReduced Y] [IsProper r] [Surjective r] [IsClosedImmersion s]
    (h : Away r s) : OntoOff r s := by
  intro W f hf
  let U : Y.Opens := ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hr : Set.range f ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    exact hf w
  have : Mono (r ∣_ U) := h.mono U fun _ hy => hy
  have : IsClosedImmersion (r ∣_ U) :=
    (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨inferInstance, inferInstance⟩
  have : Surjective (r ∣_ U) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict r U).flip inferInstance
  have : IsIso (r ∣_ U) := isIso_of_isClosedImmersion_of_surjective _
  let l := IsOpenImmersion.lift U.ι f hr
  refine ⟨l ≫ inv (r ∣_ U) ≫ (r ⁻¹ᵁ U).ι, ?_⟩
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  exact IsOpenImmersion.lift_fac _ _ _

theorem normalized_lift [IsReduced Z] [IsNoetherian Z] [IsFinite r]
    (v : ∐ actualGenericStalkSpec Z ⟶ X)
    (hv : v ≫ r = actualGenericStalkCoproductMap Z ≫ c) :
    ∃ u : (actualGenericStalkCoproductMap Z).normalization ⟶ X,
      u ≫ r = (actualGenericStalkCoproductMap Z).fromNormalization ≫ c := by
  let i := actualGenericStalkCoproductMap Z
  let t := pullback.lift _ _ hv
  let b := pullback.snd r c
  have ht : t ≫ b = i := pullback.lift_snd _ _ _
  let l := i.normalizationDesc t b ht.symm
  have hl : l ≫ b = i.fromNormalization := i.normalizationDesc_comp _ _ _
  exact ⟨l ≫ pullback.fst r c, by rw [Category.assoc, pullback.condition, ← Category.assoc, hl]⟩

theorem smooth_lift [IsReduced Z] [IsNoetherian Z] [IsFinite r] (p : Z ⟶ k)
    (v : ∐ actualGenericStalkSpec Z ⟶ X)
    (hv : v ≫ r = actualGenericStalkCoproductMap Z ≫ c) :
    ∃ u : (actualNodalSmoothComplement p).toScheme ⟶ X,
      u ≫ r = (actualNodalSmoothComplement p).ι ≫ c := by
  obtain ⟨u, hu⟩ := normalized_lift v hv
  let d := (actualGenericStalkCoproductMap Z).fromNormalization
  let j := (actualNodalSmoothComplement p).ι
  have : IsIso (pullback.snd d j) := actualGenericStalkNormalization_smoothLocus_isIso p
  refine ⟨inv (pullback.snd d j) ≫ pullback.fst d j ≫ u, ?_⟩
  rw [Category.assoc, Category.assoc, hu, ← Category.assoc (pullback.fst _ _),
    pullback.condition, Category.assoc, IsIso.inv_hom_id_assoc]

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
