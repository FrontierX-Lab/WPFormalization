import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenAcyclicFibre

/-! Vanishing of native first cohomology for a pair of open charts over an affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable {X Y U V D : Scheme.{0}} {R M : Type} [CommRing R] [CommRing M]

theorem image_sections_eq (f : D ⟶ U) (i : U ⟶ X) (k : D ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion i] [IsOpenImmersion k] (e : f ≫ i = k)
    (h : k.opensRange ≤ i.opensRange) (s : Γ(U, ⊤)) :
    (IsOpenImmersion.ΓIsoTop k).inv
        (X.presheaf.map (homOfLE h).op ((IsOpenImmersion.ΓIsoTop i).hom s)) = f.appTop s := by
  subst k
  have hn := ConcreteCategory.congr_hom (imageSections_restrict f i h)
    ((IsOpenImmersion.ΓIsoTop i).hom s)
  change (IsOpenImmersion.ΓIsoTop (f ≫ i)).inv _ =
    f.appTop ((IsOpenImmersion.ΓIsoTop i).inv ((IsOpenImmersion.ΓIsoTop i).hom s)) at hn
  rw [Iso.hom_inv_id_apply] at hn
  exact hn

def TopDifference (f : D ⟶ U) (g : D ⟶ V) : Prop :=
  ∀ z : Γ(D, ⊤), ∃ c : Γ(U, ⊤), ∃ d : Γ(V, ⊤), g.appTop d - f.appTop c = z

theorem difference_on (f : D ⟶ U) (g : D ⟶ V) (i : U ⟶ X) (j : V ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion i] [IsOpenImmersion j]
    (e : f ≫ i = g ≫ j) (hs : TopDifference f g)
    (W : X.Opens) (hW : W = (f ≫ i).opensRange) (hi : W ≤ i.opensRange) (hj : W ≤ j.opensRange)
    (z : Γ(X, W)) :
    ∃ c : Γ(X, i.opensRange), ∃ d : Γ(X, j.opensRange),
      X.presheaf.map (homOfLE hj).op d - X.presheaf.map (homOfLE hi).op c = z := by
  subst W
  let E := (IsOpenImmersion.ΓIsoTop (f ≫ i)).symm
  obtain ⟨c, d, he⟩ := hs (E.hom z)
  refine ⟨(IsOpenImmersion.ΓIsoTop i).hom c, (IsOpenImmersion.ΓIsoTop j).hom d, ?_⟩
  apply E.commRingCatIsoToRingEquiv.injective
  change (IsOpenImmersion.ΓIsoTop (f ≫ i)).inv (_ - _) = E.hom z
  rw [map_sub, image_sections_eq g j _ e.symm hj d, image_sections_eq f i _ rfl hi c]
  exact he

theorem acyclic_union (q : X ⟶ Spec (CommRingCat.of R)) (i : U ⟶ X) (j : V ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (hi : FibreAcyclic (i ≫ q)) (hj : FibreAcyclic (j ≫ q))
    (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j)
    [IsAffine D] (f : D ⟶ U) (g : D ⟶ V) (H : IsPullback f g i j) (hs : TopDifference f g) :
    FibreAcyclic q := by
  have : IsOpenImmersion f := by rw [← H.isoPullback_hom_fst]; infer_instance
  have : IsOpenImmersion g := by rw [← H.isoPullback_hom_snd]; infer_instance
  have hr : i.opensRange ⊓ j.opensRange = (f ≫ i).opensRange := by
    have aux (u v : D ⟶ U) [IsOpenImmersion u] [IsOpenImmersion v] (h : u = v) :
        u.opensRange = v.opensRange := by subst v; rfl
    rw [Scheme.Hom.opensRange_comp, aux _ _ H.isoPullback_hom_fst.symm,
      Scheme.Hom.opensRange_comp_of_isIso,
      Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.image_preimage_eq_opensRange_inf]
  refine fibre_acyclic_of_difference q i j hi hj hc ?_
    (difference_on f g i j H.w hs _ hr inf_le_left inf_le_right)
  rw [hr]
  exact isAffineOpen_opensRange _

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
