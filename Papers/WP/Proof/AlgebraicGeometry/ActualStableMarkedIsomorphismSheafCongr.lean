import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismSheaf
import Mathlib.CategoryTheory.HomCongr

/-! Original marked-isomorphism sheaves are transported by the actual family isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T U : Scheme.{0}} {g n : ℕ}
  {F₀ F₁ G₀ G₁ : StableMarkedCurveFamily S g n} (a : F₀ ≅ F₁) (b : G₀ ≅ G₁)

private abbrev cons {V W : Scheme.{0}} (f : V ⟶ W) :=
  cartesianStableFamilyFunctor (g := g) (n := n) f

private def pointCongr (p : T ⟶ S) :
    (cartesianStableFamily F₀ p ⟶ cartesianStableFamily G₀ p) ≃
      (cartesianStableFamily F₁ p ⟶ cartesianStableFamily G₁ p) :=
  (((cons p).mapIso a).homCongr ((cons p).mapIso b))

private theorem pointCongr_map (p : T ⟶ S) (q : U ⟶ T) (v : U ⟶ S) (h : q ≫ p = v)
    (x : cartesianStableFamily F₀ p ⟶ cartesianStableFamily G₀ p) :
    pointCongr a b v ((actualStableMarkedIsomorphismZariskiSheaf F₀ G₀).obj.map
      (Over.homMk q h : Over.mk v ⟶ Over.mk p).op x) =
    (actualStableMarkedIsomorphismZariskiSheaf F₁ G₁).obj.map
      (Over.homMk q h : Over.mk v ⟶ Over.mk p).op (pointCongr a b p x) := by
  subst v
  rw [actualStableMarkedIsomorphismZariskiSheaf_map_comp F₀ G₀ p q x,
    actualStableMarkedIsomorphismZariskiSheaf_map_comp F₁ G₁ p q (pointCongr a b p x)]
  let c := cartesianStableFamilyComposition p q (g := g) (n := n)
  have hF : (cons (q ≫ p)).map a.inv ≫ c.inv.app F₀ =
      c.inv.app F₁ ≫ (cons q).map ((cons p).map a.inv) := c.inv.naturality a.inv
  have hG : (cons q).map ((cons p).map b.hom) ≫ c.hom.app G₁ =
      c.hom.app G₀ ≫ (cons (q ≫ p)).map b.hom := c.hom.naturality b.hom
  change (cons (q ≫ p)).map a.inv ≫
      (c.inv.app F₀ ≫ (cons q).map x ≫ c.hom.app G₀) ≫ (cons (q ≫ p)).map b.hom =
    c.inv.app F₁ ≫ (cons q).map ((cons p).map a.inv ≫ x ≫ (cons p).map b.hom) ≫
      c.hom.app G₁
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hF, hG]

/-- The true original stable family isomorphisms induce a natural comparison of the two
original diagonal Zariski sheaves on the same base. -/
def actualStableMarkedIsomorphismZariskiSheaf_congr :
    (actualStableMarkedIsomorphismZariskiSheaf F₀ G₀).obj ≅
      (actualStableMarkedIsomorphismZariskiSheaf F₁ G₁).obj := by
  refine NatIso.ofComponents (fun V => (pointCongr a b V.unop.hom).toIso) ?_
  rintro ⟨V⟩ ⟨W⟩ f
  obtain ⟨_, v, rfl⟩ := Over.mk_surjective V
  obtain ⟨_, w, rfl⟩ := Over.mk_surjective W
  ext x
  exact pointCongr_map a b v f.unop.left w (Over.w f.unop) x

/-- Restricting the original diagonal Zariski sheaf is the same original Cartesian diagonal. -/
abbrev actualStableMarkedIsomorphismZariskiSheaf_cartesian
    (F G : StableMarkedCurveFamily S g n) (f : T ⟶ S) :
    (Over.map f).op ⋙ (actualStableMarkedIsomorphismZariskiSheaf F G).obj ≅
      (actualStableMarkedIsomorphismZariskiSheaf
        (cartesianStableFamily F f) (cartesianStableFamily G f)).obj :=
  (stableMarkedFamilyPseudofunctor g n).overMapCompPresheafHomIso (M := F) (N := G) f

end WP.AlgebraicGeometry.MarkedCurves
