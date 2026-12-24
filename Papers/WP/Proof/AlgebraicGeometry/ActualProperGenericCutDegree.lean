import Papers.WP.Proof.AlgebraicGeometry.ActualProperCutDegreeOnFlatLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualProperGenericFiniteFlatOpen

/-! A single open neighbourhood of the generic point controls the actual
inverse-image degrees of all finite closed cuts supported there. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

universe u

private theorem cut_pullback_to_open {X Y U P Z : Scheme.{u}}
    (f : X ⟶ Y) (j : U ⟶ Y) [IsOpenImmersion j]
    (v : P ⟶ X) (g : P ⟶ U) (H : IsPullback g v j f)
    (i : Z ⟶ Y) (hi : Set.range i ⊆ Set.range j) :
    ∃ (k : Z ⟶ U) (c : pullback f i ⟶ P),
      k ≫ j = i ∧ IsPullback (pullback.snd f i) c k g := by
  let k := IsOpenImmersion.lift j i hi
  have hk : k ≫ j = i := IsOpenImmersion.lift_fac j i hi
  let a := pullback.fst f i
  let b := pullback.snd f i
  have h : a ≫ f = (b ≫ k) ≫ j := by
    rw [Category.assoc, hk]
    exact pullback.condition
  let c := H.flip.lift a (b ≫ k) h
  have hc₁ : c ≫ v = a := H.flip.lift_fst a (b ≫ k) h
  have hc₂ : c ≫ g = b ≫ k := H.flip.lift_snd a (b ≫ k) h
  refine ⟨k, c, hk, (IsPullback.paste_vert_iff H hc₂.symm).mp ?_⟩
  rw [hc₁, hk]
  exact (IsPullback.of_hasPullback f i).flip

/-- The same positive degree applies to every actual finite closed cut
whose support is contained in the indicated open of the original target. -/
theorem exists_actualProperGenericCutDegree {K : Type u} [Field K]
    {X Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p] (f : X ⟶ Y) [IsProper f]
    (h : (f ⁻¹' {genericPoint Y}).Finite) (hn : (f ⁻¹' {genericPoint Y}).Nonempty) :
    ∃ (U : Scheme.{u}) (j : U ⟶ Y) (d : ℕ),
      IsAffine U ∧ IsOpenImmersion j ∧ genericPoint Y ∈ Set.range j ∧ 0 < d ∧
      ∀ {Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] [IsFinite (i ≫ p)],
        Set.range i ⊆ Set.range j →
        ∃ hCutFin : IsFinite (pullback.fst f i ≫ f ≫ p),
          letI : IsClosedImmersion (pullback.fst f i) :=
            MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
          letI := hCutFin
          actualProperCycleDegree (f ≫ p)
            (actualFiniteClosedSubschemeCycle (pullback.fst f i) (f ≫ p)) =
            (d : ℤ) * actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) := by
  obtain ⟨U, P, j, v, g, d, hAff, hOpen, hη, H, hFin, hFlat, hd, hRank⟩ :=
    exists_actualProperGenericFiniteFlatOpen f h hn
  let : IsOpenImmersion j := hOpen
  let : IsFinite g := hFin
  let : Flat g := hFlat
  refine ⟨U, j, d, hAff, hOpen, hη, hd, ?_⟩
  intro Z i hClosed hFinite hi
  obtain ⟨k, _, _, Hcut⟩ := cut_pullback_to_open f j v g H i hi
  let a := pullback.fst f i
  let b := pullback.snd f i
  let : IsFinite b := MorphismProperty.of_isPullback (P := @IsFinite) Hcut.flip hFin
  let : Flat b := MorphismProperty.of_isPullback (P := @Flat) Hcut.flip hFlat
  let : IsClosedImmersion a := MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i
    inferInstance
  have hcomm : a ≫ f ≫ p = b ≫ i ≫ p := by
    rw [← Category.assoc, pullback.condition, Category.assoc]
  let hCutFin : IsFinite (a ≫ f ≫ p) := by
    rw [hcomm]
    infer_instance
  have hr (z : Z) : b.finrank z = d :=
    (Scheme.Hom.finrank_of_isPullback _ _ g k Hcut.flip z).trans (hRank (k z))
  exact ⟨hCutFin, actualFiniteClosedSubschemeCycle_pullback_degree_of_finiteFlat
    i p f d hr⟩

end WP.AlgebraicGeometry
