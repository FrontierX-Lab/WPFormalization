import Papers.WP.Proof.AlgebraicGeometry.ActualGenericNormalizationSmoothLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStalkNormalizationComponents

/-! The original normalization is a genuine isomorphism over the
whole relative smooth locus of the original field curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K))

private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
/-- The actual open complementary to the original reduced singular scheme. -/
def actualNodalSmoothComplement : X.Opens :=
  ⟨(Set.range (actualNodalSingularι q))ᶜ,
    (actualNodalSingularι q).isClosedEmbedding.isClosed_range.isOpen_compl⟩
private abbrev g := pullback.snd (f (X := X)) (actualNodalSmoothComplement q).ι

private theorem congrPullback_snd {Z X Y : Scheme.{0}} (a : X ⟶ Z) (b b' : Y ⟶ Z)
    (h : b = b') :
    (pullback.congrHom (rfl : a = a) h).hom ≫ pullback.snd a b' = pullback.snd a b := by
  subst b'
  simp [pullback.congrHom]

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1650000 in
-- Pasting the two literal pullback squares retains the fixed normalized projection.
/-- On the whole original smooth locus, the actual normalization
projection is an isomorphism of schemes. -/
theorem actualGenericStalkNormalization_smoothLocus_isIso : IsIso (g q) := by
  let f₀ := f (X := X)
  let V := actualNodalSmoothComplement q
  let l := V.ι
  have hx (x : V.toScheme) : SmoothAt q (l x) := by
    have h : l x ∉ Set.range (actualNodalSingularι q) := x.property
    rw [actualNodalSingularι_range] at h
    exact Classical.not_not.mp h
  choose A r i hi y hy hs using
    fun x : V.toScheme ↦ actualGenericStalkNormalization_smoothAffine_isIso q (hx x)
  let T (x : V.toScheme) := pullback (i x) l
  let j (x : V.toScheme) : T x ⟶ V.toScheme := pullback.snd (i x) l
  let k (x : V.toScheme) : T x ⟶ Spec (CommRingCat.of (A x)) :=
    pullback.fst (i x) l
  have hOpen (x : V.toScheme) : IsOpenImmersion (j x) := by
    let _ : IsOpenImmersion (i x) := hi x
    infer_instance
  have hCov (x : V.toScheme) : ∃ (a : V.toScheme) (z : T a), j a z = x := by
    obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback (i x) l) (y x) x (hy x)
    exact ⟨x, z, hz⟩
  let C : V.toScheme.OpenCover :=
    Scheme.Cover.mkOfCovers V.toScheme T j hCov hOpen
  apply IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme) C
  intro x
  let E₁ := pullbackLeftPullbackSndIso f₀ l (j x)
  let E₂ := pullbackLeftPullbackSndIso f₀ (i x) (k x)
  have hEq : j x ≫ l = k x ≫ i x := pullback.condition.symm
  let E₀ := pullback.congrHom (rfl : f₀ = f₀) hEq
  let E := E₁ ≪≫ E₀ ≪≫ E₂.symm
  have hFirst : E₁.hom ≫ pullback.snd f₀ (j x ≫ l) =
      pullback.snd (g q) (j x) := pullbackLeftPullbackSndIso_hom_snd _ _ _
  have hSecond : E₂.inv ≫ pullback.snd (pullback.snd f₀ (i x)) (k x) =
      pullback.snd f₀ (k x ≫ i x) := by
    rw [← pullbackLeftPullbackSndIso_hom_snd, Iso.inv_hom_id_assoc]
  have hE : E.hom ≫ pullback.snd (pullback.snd f₀ (i x)) (k x) =
      pullback.snd (g q) (j x) := by
    change (E₁.hom ≫ E₀.hom ≫ E₂.inv) ≫ _ = _
    rw [Category.assoc, Category.assoc, hSecond, congrPullback_snd f₀ _ _ hEq, hFirst]
  let _ : IsIso (pullback.snd f₀ (i x)) := hs x
  let _ : IsIso (E.hom ≫ pullback.snd (pullback.snd f₀ (i x)) (k x)) := inferInstance
  change IsIso (pullback.snd (g q) (j x))
  rw [← hE]
  infer_instance

variable [CharZero K] [LocallyOfFiniteType q]

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1700000 in
-- Base change the genuine open coproduct summand into the exact original smooth locus.
/-- The actual smooth part of every original normalized component
maps by an open immersion to the actual original smooth locus. -/
theorem actualNormalizedComponent_openImmersion_overSmoothComplement
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1)) :
    IsOpenImmersion (pullback.snd
      (actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
        actualReducedCurveComponentι (e j))
      (actualNodalSmoothComplement q).ι) := by
  let f₀ := f (X := X)
  let S₀ := actualNodalSmoothComplement q
  let C (k : Fin (n + 1)) := actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))
  let E := actualGenericStalkNormalization_componentsIso e q
  let i := Sigma.ι C j ≫ E.inv
  let _ : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (Sigma.ι C j ≫ E.inv))
  have hi : i ≫ f₀ =
      actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
        actualReducedCurveComponentι (e j) := by
    change (Sigma.ι C j ≫ E.inv) ≫ f₀ = _
    have hE : E.hom ≫ actualReducedCurveComponentNormalizationMap e = f₀ :=
      actualGenericStalkNormalization_componentsIso_over e q
    rw [← hE, Category.assoc, Iso.inv_hom_id_assoc]
    exact Sigma.ι_comp_desc _ _
  rw [← hi]
  let u := pullback.fst (i ≫ f₀) S₀.ι
  let v := pullback.snd (i ≫ f₀) S₀.ι
  let F := pullback.fst f₀ S₀.ι
  let G := pullback.snd f₀ S₀.ι
  have h0 : u ≫ (i ≫ f₀) = v ≫ S₀.ι := pullback.condition
  have h1 : (u ≫ i) ≫ f₀ = v ≫ S₀.ι := (Category.assoc u i f₀).trans h0
  let w := pullback.lift (u ≫ i) v h1
  have hFirst : w ≫ F = u ≫ i := pullback.lift_fst _ _ _
  have hSecond : w ≫ G = v := pullback.lift_snd _ _ _
  have H : IsPullback u w i F :=
    (show IsPullback u (w ≫ G) (i ≫ f₀) S₀.ι by
      rw [hSecond]
      exact IsPullback.of_hasPullback _ _).of_bot hFirst.symm (IsPullback.of_hasPullback f₀ S₀.ι)
  let _ : IsOpenImmersion w :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) H inferInstance
  let _ : IsIso G := actualGenericStalkNormalization_smoothLocus_isIso q
  have hOpen : IsOpenImmersion (w ≫ G) := inferInstance
  rw [hSecond] at hOpen
  exact hOpen

end WP.AlgebraicGeometry.MarkedCurves
