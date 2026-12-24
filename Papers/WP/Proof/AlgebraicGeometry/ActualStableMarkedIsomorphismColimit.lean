import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteDiagonal
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-! The actual isomorphism sets of stable curves commute with affine
transition limits of quasi-compact quasi-separated test schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] {S : Scheme.{0}}
    (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
    (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

/-- The actual test diagram, with its common base remembered. -/
abbrev actualTestOverDiagram : I ⥤ Over S where
  obj i := Over.mk (t.app i)
  map {i j} f := Over.homMk (D.map f) (by
    change D.map f ≫ t.app j = t.app i
    simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] using
      t.naturality f)
  map_id i := by ext; exact D.map_id i
  map_comp f g := by ext; exact D.map_comp f g

/-- The original cone lifted to the slice over the family base. -/
def actualTestOverCone : Cone (actualTestOverDiagram D t) where
  pt := Over.mk q
  π := {
    app i := Over.homMk (c.π.app i) (hq i)
    naturality := by
      intro i j f
      ext
      change 𝟙 c.pt ≫ c.π.app j = c.π.app i ≫ D.map f
      rw [Category.id_comp, c.w f] }

variable [IsCofiltered I] [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i, CompactSpace ↥(D.obj i)] [∀ i, QuasiSeparatedSpace ↥(D.obj i)]

set_option maxHeartbeats 1800000 in
-- Convert both the factorization and the eventual equality of actual scheme morphisms.
/-- A locally finitely presented representative computes a filtered colimit
on a genuine affine-transition limit. -/
def actualRepresentableTest_isColimit (hc : IsLimit c) (P : (Over S)ᵒᵖ ⥤ Type)
    (Y : Over S) (E : P.RepresentableBy Y) [LocallyOfFinitePresentation Y.hom] :
    IsColimit (P.mapCocone (actualTestOverCone D t c q hq).op) := by
  classical
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    let a : Over.mk q ⟶ Y := E.homEquiv.symm x
    have h : c.π ≫ t = (Functor.const I).map (a.left ≫ Y.hom) := by
      ext i
      change c.π.app i ≫ t.app i = a.left ≫ Y.hom
      exact (hq i).trans (Over.w a).symm
    obtain ⟨i, f, hf, hw⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
      D t Y.hom c hc a.left h
    let b : Over.mk (t.app i) ⟶ Y := Over.homMk f hw
    let k : Over.mk q ⟶ Over.mk (t.app i) := Over.homMk (c.π.app i) (hq i)
    refine ⟨op i, E.homEquiv b, ?_⟩
    change x = P.map k.op (E.homEquiv b)
    rw [← E.homEquiv_comp, show k ≫ b = a by ext; exact hf]
    exact (E.homEquiv.apply_symm_apply _).symm
  · intro i x y h
    let a : Over.mk (t.app i.unop) ⟶ Y := E.homEquiv.symm x
    let b : Over.mk (t.app i.unop) ⟶ Y := E.homEquiv.symm y
    let k : Over.mk q ⟶ Over.mk (t.app i.unop) := Over.homMk (c.π.app i.unop) (hq i.unop)
    have he : k ≫ a = k ≫ b := by
      apply E.homEquiv.injective
      rw [E.homEquiv_comp, E.homEquiv_comp, show E.homEquiv a = x from
        E.homEquiv.apply_symm_apply _, show E.homEquiv b = y from E.homEquiv.apply_symm_apply _]
      exact h
    have h' : c.π.app i.unop ≫ a.left = c.π.app i.unop ≫ b.left :=
      congrArg (fun z : Over.mk q ⟶ Y => z.left) he
    obtain ⟨j, f, hf⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType D t Y.hom
      c hc a.left b.left (Over.w a).symm (Over.w b).symm h'
    let u : Over.mk (t.app j) ⟶ Over.mk (t.app i.unop) := (actualTestOverDiagram D t).map f
    have hu : u ≫ a = u ≫ b := by ext; exact hf
    refine ⟨op j, f.op, ?_⟩
    change P.map u.op x = P.map u.op y
    have hh := congrArg E.homEquiv hu
    rw [E.homEquiv_comp, E.homEquiv_comp, show E.homEquiv a = x from
      E.homEquiv.apply_symm_apply _, show E.homEquiv b = y from E.homEquiv.apply_symm_apply _] at hh
    exact hh

/-- The diagonal of the stable-curve groupoid commutes with these filtered
colimits, including existence, comparison and eventual equality of isomorphisms. -/
def actualStableMarkedIsomorphism_isColimit (hc : IsLimit c) {g n : ℕ}
    (F G : StableMarkedCurveFamily S g n) (s : S ⟶ Spec (CommRingCat.of ℂ))
    (hr : 2 < 2 * g + n) :
    IsColimit ((actualStableMarkedIsomorphismFppfSheaf F G).obj.mapCocone
      (actualTestOverCone D t c q hq).op) := by
  classical
  exact Classical.choice (show Nonempty _ from by
    obtain ⟨Y, ⟨E⟩, _, _, _, hY⟩ := exists_actualStableFiniteDiagonal F G s hr
    exact ⟨actualRepresentableTest_isColimit D t c q hq hc _ Y E⟩)

end WP.AlgebraicGeometry.MarkedCurves
