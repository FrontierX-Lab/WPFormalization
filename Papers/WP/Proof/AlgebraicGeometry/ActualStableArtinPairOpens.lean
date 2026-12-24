import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinSocleInduction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinFieldOpens

/-! Lifting a two-affine cover with smooth overlap from the residue curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue

open WP.Geometry.Prestable

variable {A : Type} [CommRing A] {g n : ℕ}

private def Pair (g n : ℕ) (A : Type) [CommRing A] (_ρ : A →+* ℂ) : Prop :=
  ∀ F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n,
    ∃ U V : F.prestable.curve.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ ∧
      Smooth (V.ι ≫ F.prestable.projection)

private theorem base (ρ : A →+* ℂ) (hρ : Function.Bijective ρ) : Pair g n A ρ := by
  intro F
  let p := F.prestable.projection
  let : LocallyOfFinitePresentation p := F.prestable.lfp
  let : IsIso (CommRingCat.ofHom ρ) := (ConcreteCategory.isIso_iff_bijective _).mpr hρ
  let i := sp ρ
  let a := pullback.fst p i
  let q := pullback.snd p i
  obtain ⟨U, V, hU, hV, hc, hs⟩ := field_opens q (F.prestable.geometricFibres ℂ i)
  let b := inv a
  have hb : b ≫ q ≫ i = p := by
    rw [show q ≫ i = a ≫ p from pullback.condition.symm]
    exact IsIso.inv_hom_id_assoc _ _
  refine ⟨b ⁻¹ᵁ U, b ⁻¹ᵁ V, hU.preimage b, hV.preimage b, ?_, ?_⟩
  · rw [← Scheme.Hom.preimage_sup, hc, Scheme.Hom.preimage_top]
  have h : Smooth ((b ⁻¹ᵁ V).ι ≫ b ≫ q ≫ i) := by
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc, ← Category.assoc V.ι]
    infer_instance
  rw [hb] at h
  exact h

private theorem step [IsLocalRing A] [IsArtinianRing A] (ρ : A →+* ℂ)
    (e : A) (he : e ≠ 0) (hm : e ∈ IsLocalRing.maximalIdeal A)
    (hk : ∀ m ∈ IsLocalRing.maximalIdeal A, m * e = 0)
    (u : (A ⧸ Ideal.span {e}) →+* ℂ) (ih : Pair g n _ u) : Pair g n A ρ := by
  intro F
  let p := F.prestable.projection
  let j := sp (Ideal.Quotient.mk (Ideal.span ({e} : Set A)))
  let a := pullback.fst p j
  let q := pullback.snd p j
  let : IsProper p := F.prestable.proper
  let : Flat p := F.prestable.flat
  let : LocallyOfFinitePresentation p := F.prestable.lfp
  have ha : IsPullback a q p j := IsPullback.of_hasPullback _ _
  let : IsClosedImmersion a := MorphismProperty.of_isPullback ha.flip (SocleCover.cut_closed e)
  let : Surjective a := MorphismProperty.of_isPullback ha.flip
    (show Surjective j from ⟨FourChart.LocalNode.onto_cut (hk e hm)⟩)
  have lift (L : (pullback p j).Opens) (hl : IsAffineOpen L) :
      ∃ W : F.prestable.curve.Opens, IsAffineOpen W ∧ a ⁻¹ᵁ W = L := by
    obtain ⟨W, hW, hw⟩ := a.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp L.isOpen
    let M : F.prestable.curve.Opens := ⟨W, hW⟩
    have hM : a ⁻¹ᵁ M = L := SetLike.coe_injective hw
    exact ⟨M, SocleCover.affine_open_thickening he (hk e hm) hk ha
      (show IsAffineOpen (a ⁻¹ᵁ M) by rw [hM]; exact hl), hM⟩
  obtain ⟨U, V, hU, hV, hc, hs⟩ := ih (cartesianStableFamily F j)
  obtain ⟨L, hL, hl⟩ := lift U hU
  obtain ⟨M, hM, hM'⟩ := lift V hV
  refine ⟨L, M, hL, hM, ?_, ?_⟩
  · have heq : a ⁻¹ᵁ (L ⊔ M) = a ⁻¹ᵁ ⊤ := by
      rw [Scheme.Hom.preimage_sup, hl, hM', hc, Scheme.Hom.preimage_top]
    exact SetLike.coe_injective (Set.preimage_injective.mpr a.surjective
      (congrArg (fun T : (pullback p j).Opens => (T : Set ↥(pullback p j))) heq))
  have hI : (Ideal.span ({e} : Set A)) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, pow_two, hk e hm]
  let : Smooth ((a ⁻¹ᵁ M).ι ≫ q) := by rw [hM']; exact hs
  exact smooth_lift hI ((isPullback_morphismRestrict a M).paste_vert ha)

theorem artin_opens [IsLocalRing A] [IsArtinianRing A]
    (ρ : A →+* ℂ) (hρ : Function.Surjective ρ)
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n) :
    ∃ U V : F.prestable.curve.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ ∧
      Smooth (V.ι ≫ F.prestable.projection) :=
  actualLocalArtinSocleInduction (Pair g n) (fun _ _ => base)
    (fun _ _ _ _ r e he hm hk u _ => step r e he hm hk u) ρ hρ F

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.ArtinGlue
