import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgeRest

/-! Comparison of the retained component with the full normalization. -/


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

variable [ny : IsNoetherian Y] [ry : IsReduced Y] [ft : LocallyOfFiniteType q]
    [nx : IsNoetherian X] [rx : IsReduced X] [cs : IsClosedImmersion s]

local notation "ν" => Scheme.Hom.fromNormalization (actualGenericStalkCoproductMap Y)
local notation "N" => Scheme.Hom.normalization (actualGenericStalkCoproductMap Y)
local notation "Ω" => actualNodalSmoothComplement (r ≫ q)

omit ny nx rx in
theorem Retained.generic_smooth (H : Retained q s r) (hn : AtWorstNodal (r ≫ q))
    (x : genericPoints X) : SmoothAt q (r x.val) := by
  have := H.finite
  let U : Y.Opens := ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have : IsIso (r ∣_ U) := iso_off H.away H.onto
  let i := (r ⁻¹ᵁ U).ι
  have : IsOpenImmersion (i ≫ r) := by
    unfold i
    rw [← morphismRestrict_ι]
    infer_instance
  let w : (r ⁻¹ᵁ U).toScheme := ⟨x.val, H.general x⟩
  apply actualSmoothAt_of_etaleLift q (i ≫ r) w
  rw [Category.assoc]
  exact smoothAt_openImmersion (r ≫ q) i
    (actualNodal_componentGenericPoint_smoothAt (r ≫ q) hn (genericPoints.component x).property
      (genericPoints.isGenericPoint x))

omit [LocallyOfFiniteType q] in
theorem smooth_normal_section (a : E ⟶ Y) (ha : ∀ w, SmoothAt q (a w)) :
    ∃ b : E ⟶ N, b ≫ ν = a := by
  let U := actualNodalSmoothComplement q
  have hu : Set.range a ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    change a w ∉ Set.range (actualNodalSingularι q)
    rw [actualNodalSingularι_range]
    exact fun h => h (ha w)
  have : IsIso (pullback.snd ν U.ι) := actualGenericStalkNormalization_smoothLocus_isIso q
  let f := IsOpenImmersion.lift U.ι a hu
  refine ⟨f ≫ inv (pullback.snd ν U.ι) ≫ pullback.fst ν U.ι, ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  exact IsOpenImmersion.lift_fac _ _ _

theorem Retained.to_full (H : Retained q s r) (hn : AtWorstNodal (r ≫ q))
    [IsFinite ν] : ∃ v : (Ω).toScheme ⟶ N, v ≫ ν = (Ω).ι ≫ r := by
  obtain ⟨v, hv⟩ := smooth_normal_section (q := q) (actualGenericStalkCoproductMap X ≫ r) (by
    intro x
    obtain ⟨y, t, rfl⟩ := (sigmaOpenCover (actualGenericStalkSpec X)).exists_eq x
    let _ : Field (X.presheaf.stalk y.val) :=
      (isField_stalk_of_closure_mem_irreducibleComponents X _ y.property).toField
    let _ : Subsingleton ↥(actualGenericStalkSpec X y) :=
      PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField _)
    have h := H.generic_smooth hn y
    change SmoothAt q ((Sigma.ι (actualGenericStalkSpec X) y ≫ actualGenericStalkCoproductMap X ≫
      r) t)
    erw [← Category.assoc, actualGenericStalkCoproductMap, Sigma.ι_comp_desc, Scheme.Hom.comp_apply,
      @Subsingleton.elim ↥(actualGenericStalkSpec X y) inferInstance t
        (IsLocalRing.closedPoint (X.presheaf.stalk y.val)), X.fromSpecStalk_closedPoint]
    exact h)
  exact smooth_lift _ v hv

omit nx rx ft in
theorem Retained.from_full (H : Retained q s r) (hn : AtWorstNodal q) :
    ∃ u : N ⟶ X, u ≫ r = ν := by
  have hg : General (𝟙 Y) s := by
    rintro x ⟨w, hw⟩
    have he : Set.range s = {s w} := by
      ext z
      constructor
      · rintro ⟨v, rfl⟩
        exact congrArg s (Subsingleton.elim v w)
      rintro rfl
      exact Set.mem_range_self _
    exact actualNodalGenericPoints_avoid_closed q hn (s w)
      (he ▸ s.isClosedEmbedding.isClosed_range) x hw.symm
  have := H.finite
  obtain ⟨v, hv⟩ := H.onto _ hg.off
  obtain ⟨u, hu⟩ := normalized_lift v hv
  exact ⟨u, hu.trans (Category.comp_id _)⟩

omit ft nx in
theorem Retained.comp (H : Retained q s r)
    {u : N ⟶ X} (hu : u ≫ r = ν)
    {v : (Ω).toScheme ⟶ N} (hv : v ≫ ν = (Ω).ι ≫ r) :
    v ≫ u = (Ω).ι := by
  have := H.finite
  apply cancel_away H.away _ _ _ rfl
  · exact H.general.dense.preimage (Ω).ι.isOpenEmbedding.isOpenMap
  rw [Category.assoc, hu, hv]

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
