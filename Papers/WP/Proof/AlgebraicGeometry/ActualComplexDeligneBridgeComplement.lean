import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgeUnique

/-! Finiteness away from a single contracted fibre. -/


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

theorem closed_off [IsClosedImmersion s] [IsProper r]
    (h : Away r s) :
    let U : Y.Opens := ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    IsClosedImmersion (r ∣_ U) := by
  intro U
  have := h.mono U fun _ hy => hy
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨inferInstance, inferInstance⟩

theorem finite_of_away [IsClosedImmersion s] [IsProper r]
    (h : Away r s) (hs : (r ⁻¹' Set.range s).Finite) : IsFinite r := by
  let U : Y.Opens := ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have : IsClosedImmersion (r ∣_ U) := closed_off h
  apply +allowSynthFailures IsFinite.of_isProper_of_locallyQuasiFinite
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  by_cases hy : y ∈ Set.range s
  · exact hs.subset (Set.preimage_mono (Set.singleton_subset_iff.mpr hy))
  apply Set.Subsingleton.finite
  intro a ha b hb
  change r a = y at ha
  change r b = y at hb
  let W := r ⁻¹ᵁ U
  let u : W.toScheme := ⟨a, show r a ∉ Set.range s from ha.symm ▸ hy⟩
  let v : W.toScheme := ⟨b, show r b ∉ Set.range s from hb.symm ▸ hy⟩
  have huv : (r ∣_ U) u = (r ∣_ U) v := by
    apply U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
    exact ha.trans hb.symm
  exact congrArg W.ι ((r ∣_ U).isClosedEmbedding.injective huv)

theorem iso_off [IsReduced Y] [IsClosedImmersion s] [IsProper r]
    (h : Away r s) (ho : OntoOff r s) :
    let U : Y.Opens := ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    IsIso (r ∣_ U) := by
  intro U
  have : IsClosedImmersion (r ∣_ U) := closed_off h
  obtain ⟨u, hu⟩ := ho U.ι fun w => w.property
  let A := (isPullback_morphismRestrict r U).flip
  let v := A.lift u (𝟙 _) (hu.trans (Category.id_comp _).symm)
  have hv : v ≫ (r ∣_ U) = 𝟙 _ := A.lift_snd _ _ _
  have : Surjective (r ∣_ U) := by
    constructor
    intro x
    exact ⟨v x, congrArg (fun f : U.toScheme ⟶ U.toScheme => f x) hv⟩
  exact isIso_of_isClosedImmersion_of_surjective _

theorem closed_lift [IsReduced Z] [IsClosedImmersion r] (f : Z ⟶ Y)
    (h : Set.range f ⊆ Set.range r) : ∃ g, g ≫ r = f := by
  let v := pullback.fst f r
  have : Surjective v := by
    constructor
    intro x
    obtain ⟨y, hy⟩ := h (Set.mem_range_self x)
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback f r) x y hy.symm
    exact ⟨w, hw⟩
  have : IsIso v := isIso_of_isClosedImmersion_of_surjective v
  exact ⟨inv v ≫ pullback.snd f r, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem onto_rest [IsReduced Y] [IsClosedImmersion s] (h : OntoOff c s)
    (i : X ⟶ Z) [IsClosedImmersion i] (hi : c ⁻¹' (Set.range s)ᶜ ⊆ Set.range i) :
    OntoOff (i ≫ c) s := by
  intro W f hf
  let U : Y.Opens := ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hr : Set.range f ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    exact hf w
  obtain ⟨v, hv⟩ := h U.ι fun w => w.property
  obtain ⟨g, hg⟩ := closed_lift v (r := i) (by
    rintro _ ⟨w, rfl⟩
    apply hi
    change (v ≫ c) w ∉ _
    rw [hv]
    exact w.property)
  refine ⟨IsOpenImmersion.lift U.ι f hr ≫ g, ?_⟩
  rw [Category.assoc, ← Category.assoc g, hg, hv, IsOpenImmersion.lift_fac]

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
