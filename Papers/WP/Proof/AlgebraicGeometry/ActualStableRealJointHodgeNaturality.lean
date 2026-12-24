import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeHolomorphic

/-! Naturality of Hodge transition matrices under maps of affine comparison schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

local notation "ground" => Spec (CommRingCat.of ℂ)

private theorem eqLeg {M : Type} [CommRing M] {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of M)}
    {s : Site} {a b : Algebra s.ring M} {f g : Y ⟶ s.family.prestable.curve}
    {ha : let _ := a; Module.Flat s.ring M} {hb : let _ := b; Module.Flat s.ring M}
    {hf : let _ := a; IsPullback f p s.projection (Spec.algebraMap s.ring M)}
    {hg : let _ := b; IsPullback g p s.projection (Spec.algebraMap s.ring M)}
    (e : (let _ := a; Spec.algebraMap s.ring M) = (let _ := b; Spec.algebraMap s.ring M))
    (h : f = g) : (⟨s,a,ha,f,hf⟩ : Leg p) = ⟨s,b,hb,g,hg⟩ := by
  have he := Spec.map_injective e
  have hab : a = b := Algebra.algebra_ext a b fun x => ConcreteCategory.congr_hom he x
  subst b
  subst g
  rfl

variable {A B L M : CommRingCat.{0}} {q : Spec A ⟶ ground} {p : Spec B ⟶ ground}
    {G : StableMarkedCurveFamily (Spec A) 4 0} {F : StableMarkedCurveFamily (Spec B) 4 0}

namespace AffineComparison

theorem compare_natural (D : AffineComparison q p G F L) (E : AffineComparison q p G F M)
    (u : L ⟶ M) (hu : Etale (Spec.map u)) (h : E.span.Factors D.span (Spec.map u))
    (s : Primal 4 G.prestable.projection) (t : Primal 4 F.prestable.projection) :
    (D.compare s t).map u.hom = E.compare s t := by
  obtain ⟨hl,hr,f,hf,hfl,hfr⟩ := h
  let _ : Algebra L M := u.hom.toAlgebra
  let _ : Module.Flat L M := Flat.SpecMap_iff.mp (show Flat (Spec.map u) by infer_instance)
  have H : IsPullback f E.projection D.projection (Spec.algebraMap L M) := by
    apply IsPullback.of_right _ hf D.span.leftCart
    rw [hfl,hl]
    exact E.span.leftCart
  have left : (D.fromLeft s).restrict H = E.fromLeft s := by
    refine eqLeg ?_ hfl
    change Spec.map (Spec.preimage D.span.left ≫ u) =
      Spec.map (Spec.preimage E.span.left)
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact hl
  have right : (D.fromRight t).restrict H = E.fromRight t := by
    refine eqLeg ?_ hfr
    change Spec.map (Spec.preimage D.span.right ≫ u) =
      Spec.map (Spec.preimage E.span.right)
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    exact hr
  have he := Leg.matrix_restrict H (D.fromLeft s) (D.fromRight t)
  rw [left,right] at he
  exact he.symm

end AffineComparison

section Affine

variable {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    {C : MarkedChartSpan q p G F X} {D : MarkedChartSpan q p G F Y} {u : X ⟶ Y}

theorem reindex_factors (h : C.Factors D u) :
    (C.reindex X.isoSpec.inv).Factors (D.reindex Y.isoSpec.inv) (Spec.map u.appTop) := by
  obtain ⟨hl,hr,f,hf,hfl,hfr⟩ := h
  let a := X.isoSpec.inv
  let b := Y.isoSpec.inv
  let i := pullback.fst C.projection a
  let j := pullback.snd C.projection a
  let k := Spec.map u.appTop
  have he : k ≫ b = a ≫ u := Scheme.isoSpec_inv_naturality u
  have hz : (i ≫ f) ≫ D.projection = (j ≫ k) ≫ b := by
    rw [Category.assoc,hf,← Category.assoc]
    rw [show i ≫ C.projection = j ≫ a from pullback.condition, Category.assoc, Category.assoc, he]
  refine ⟨?_,?_,pullback.lift _ _ hz,pullback.lift_snd _ _ _,?_,?_⟩
  · change k ≫ b ≫ D.left = a ≫ C.left
    rw [← Category.assoc,he,Category.assoc,hl]
  · change k ≫ b ≫ D.right = a ≫ C.right
    rw [← Category.assoc,he,Category.assoc,hr]
  · change pullback.lift _ _ hz ≫ pullback.fst _ b ≫ D.toLeft = i ≫ C.toLeft
    rw [pullback.lift_fst_assoc,Category.assoc,hfl]
  · change pullback.lift _ _ hz ≫ pullback.fst _ b ≫ D.toRight = i ≫ C.toRight
    rw [pullback.lift_fst_assoc,Category.assoc,hfr]

theorem etale_appTop (hu : Etale u) : Etale (Spec.map u.appTop) := by
  have h : Spec.map u.appTop = X.isoSpec.inv ≫ u ≫ Y.isoSpec.hom := by
    rw [← Scheme.isoSpec_hom_naturality, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

def onAffine (C : MarkedChartSpan q p G F X) (hl : Etale C.left) (hr : Etale C.right) :
    AffineComparison q p G F Γ(X, ⊤) where
  span := C.reindex X.isoSpec.inv
  left := by change Etale (X.isoSpec.inv ≫ C.left); infer_instance
  right := by change Etale (X.isoSpec.inv ≫ C.right); infer_instance

end Affine

theorem compare_along (D : EtaleComparison q p G F)
    {X : Scheme.{0}} [IsAffine X] (C : MarkedChartSpan q p G F X)
    (hl : Etale C.left) (hr : Etale C.right) (u : X ⟶ D.W) (hu : Etale u)
    (h : C.Factors D.span u)
    (s : Primal 4 G.prestable.projection) (t : Primal 4 F.prestable.projection) :
    (D.whole.compare s t).map u.appTop.hom = (onAffine C hl hr).compare s t := by
  let _ := D.isAffine Newton.stable
  exact D.whole.compare_natural (onAffine C hl hr) u.appTop (etale_appTop hu)
    (reindex_factors h) s t

end WP.AlgebraicGeometry.MarkedCurves.Hodge
