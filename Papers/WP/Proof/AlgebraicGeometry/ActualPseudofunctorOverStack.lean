import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Sites.Over

/-! The actual slice site of the base, with descent tested on the original domains. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe u v a b w

namespace WP.AlgebraicGeometry

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a, b}) {B : C}

/-- The original pseudofunctor restricted along the forgetful functor of the slice. -/
abbrev actualPseudofunctorOver (B : C) :=
  (Over.forget B).op.toPseudofunctor.comp F

namespace ActualSliceDescent

local notation "G" => actualPseudofunctorOver F B

private theorem comp_left {S T Y : Over B} (u : T ⟶ S) (v : Y ⟶ T) (q : Y ⟶ S)
    (h : v ≫ u = q) :
    (G).mapComp' u.op.toLoc v.op.toLoc q.op.toLoc (by subst q; rfl) =
      F.mapComp' u.left.op.toLoc v.left.op.toLoc q.left.op.toLoc (by subst q; rfl) := by
  subst q
  refine ((G).mapComp'_eq_mapComp u.op.toLoc v.op.toLoc).trans
    (Eq.trans ?_ (F.mapComp'_eq_mapComp u.left.op.toLoc v.left.op.toLoc).symm)
  change F.map₂Iso (eqToIso (rfl : (v.left ≫ u.left).op.toLoc =
    u.left.op.toLoc ≫ v.left.op.toLoc)) ≪≫ F.mapComp u.left.op.toLoc v.left.op.toLoc = _
  simp only [op_comp, Quiver.Hom.comp_toLoc, eqToIso_refl, CategoryTheory.Functor.mapIso_refl]
  exact Iso.refl_trans _

variable {ι : Type w} {S : Over B} {X : ι → Over B} (f : ∀ i, X i ⟶ S)

private abbrev domains (i : ι) := (f i).left

private abbrev test {Y : C} (q : Y ⟶ S.left) : Over.mk (q ≫ S.hom) ⟶ S :=
  Over.homMk q rfl

private abbrev leg {Y : C} (q : Y ⟶ S.left) {i : ι}
    (x : Y ⟶ (X i).left) (hx : x ≫ (f i).left = q) :
    Over.mk (q ≫ S.hom) ⟶ X i :=
  Over.homMk x (by change x ≫ (X i).hom = q ≫ S.hom; rw [← Over.w (f i), ← Category.assoc, hx])

private theorem leg_eq {Y : C} (q : Y ⟶ S.left) {i : ι}
    (x : Y ⟶ (X i).left) (hx : x ≫ (f i).left = q) :
    leg f q x hx ≫ f i = test q := by
  ext
  exact hx

private theorem pull_left {X₁ X₂ U V : Over B}
    {M₁ : (G).obj (.mk (op X₁))} {M₂ : (G).obj (.mk (op X₂))}
    {a : U ⟶ X₁} {b : U ⟶ X₂}
    (m : ((G).map a.op.toLoc).toFunctor.obj M₁ ⟶ ((G).map b.op.toLoc).toFunctor.obj M₂)
    (k : V ⟶ U) (x : V ⟶ X₁) (y : V ⟶ X₂) (hx : k ≫ a = x) (hy : k ≫ b = y) :
    pullHom (F := G) (f₁ := a) (f₂ := b) (M₁ := M₁) (M₂ := M₂) m k x y hx hy =
      pullHom (F := F) (f₁ := a.left) (f₂ := b.left) (M₁ := M₁) (M₂ := M₂)
        m k.left x.left y.left (congrArg Over.Hom.left hx) (congrArg Over.Hom.left hy) := by
  unfold pullHom
  rw [comp_left F a k x hx, comp_left F b k y hy]
  rfl

/-- Every test in the ambient category has its prescribed structural morphism to the base. -/
private def underlying (D : (G).DescentData f) : F.DescentData (domains f) where
  obj i := D.obj i
  hom Y q i j x y hx hy :=
    D.hom (test q) (leg f q x hx) (leg f q y hy) (leg_eq f q x hx) (leg_eq f q y hy)
  hom_self Y q i x hx := D.hom_self (test q) (leg f q x hx) (leg_eq f q x hx)
  hom_comp Y q i j l x y z hx hy hz :=
    D.hom_comp (test q) (leg f q x hx) (leg f q y hy) (leg f q z hz)
      (leg_eq f q x hx) (leg_eq f q y hy) (leg_eq f q z hz)
  pullHom_hom V Y k q r h i j x y hx hy t u ht hu := by
    let l : Over.mk (r ≫ S.hom) ⟶ Over.mk (q ≫ S.hom) :=
      Over.homMk k (by
        change k ≫ q ≫ S.hom = r ≫ S.hom
        rw [← Category.assoc, h])
    have ht' : t ≫ (f i).left = r := by rw [← ht, Category.assoc, hx, h]
    have hu' : u ≫ (f j).left = r := by rw [← hu, Category.assoc, hy, h]
    have e := D.pullHom_hom l (test q) (test r) (by ext; exact h)
      (leg f q x hx) (leg f q y hy) (leg_eq f q x hx) (leg_eq f q y hy)
      (leg f r t ht') (leg f r u hu') (by ext; exact ht) (by ext; exact hu)
    rw [pull_left] at e
    exact e

private theorem underlying_hom (D : (G).DescentData f) {Y : Over B}
    (q : Y ⟶ S) {i j : ι} (x : Y ⟶ X i) (y : Y ⟶ X j)
    (hx : x ≫ f i = q) (hy : y ≫ f j = q) :
    (underlying F f D).hom q.left x.left y.left
      (congrArg Over.Hom.left hx) (congrArg Over.Hom.left hy) = D.hom q x y hx hy := by
  obtain ⟨Y, p, rfl⟩ := Over.mk_surjective Y
  obtain ⟨q, hq, rfl⟩ := Over.homMk_surjective q
  change Y ⟶ S.left at q
  change q ≫ S.hom = p at hq
  subst p
  rfl

private theorem original_hom (M : (G).obj (.mk (op S))) {Y : Over B}
    (q : Y ⟶ S) {i j : ι} (x : Y ⟶ X i) (y : Y ⟶ X j)
    (hx : x ≫ f i = q) (hy : y ≫ f j = q) :
    (((G).toDescentData f).obj M).hom q x y hx hy =
      ((F.toDescentData (domains f)).obj M).hom q.left x.left y.left
        (congrArg Over.Hom.left hx) (congrArg Over.Hom.left hy) := by
  dsimp only [Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj]
  rw [comp_left F (f i) x q hx, comp_left F (f j) y q hy]

private def lowerArrow {M N : (G).obj (.mk (op S))}
    (m : ((G).toDescentData f).obj M ⟶ ((G).toDescentData f).obj N) :
    (F.toDescentData (domains f)).obj M ⟶ (F.toDescentData (domains f)).obj N where
  hom i := m.hom i
  comm Y q i j x y hx hy := by
    have e := m.comm (test q) (leg f q x hx) (leg f q y hy)
      (leg_eq f q x hx) (leg_eq f q y hy)
    rw [original_hom, original_hom] at e
    exact e

private theorem equivalence
    [(F.toDescentData (domains f)).IsEquivalence] : ((G).toDescentData f).IsEquivalence := by
  let A := F.toDescentData (domains f)
  let H := (G).toDescentData f
  let : H.Faithful := ⟨by
    intro M N x y h
    apply A.map_injective
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    exact congrArg (fun m : H.obj M ⟶ H.obj N => m.hom i) h⟩
  let : H.Full := ⟨by
    intro M N m
    let t := lowerArrow F f m
    refine ⟨A.preimage t, Pseudofunctor.DescentData.hom_ext fun i => ?_⟩
    exact congrArg (fun b : A.obj M ⟶ A.obj N => b.hom i) (A.map_preimage t)⟩
  let : H.EssSurj := ⟨by
    intro D
    let L := underlying F f D
    let M := A.objPreimage L
    let e : A.obj M ≅ L := A.objObjPreimageIso L
    let a (i : ι) : (H.obj M).obj i ≅ D.obj i :=
      { hom := e.hom.hom i
        inv := e.inv.hom i
        hom_inv_id := congrArg (fun b : A.obj M ⟶ A.obj M => b.hom i) e.hom_inv_id
        inv_hom_id := congrArg (fun b : L ⟶ L => b.hom i) e.inv_hom_id }
    refine ⟨M, ⟨Pseudofunctor.DescentData.isoMk a ?_⟩⟩
    intro Y q i j x y hx hy
    rw [original_hom, ← underlying_hom F f D q x y hx hy]
    exact e.hom.comm q.left x.left y.left
      (congrArg Over.Hom.left hx) (congrArg Over.Hom.left hy)⟩
  exact {}

end ActualSliceDescent

/-- Stack conditions at the domains of all arrows to a fixed base give the actual
stack on the corresponding slice site, with all the original pullback functors. -/
theorem actualPseudofunctorOver_isStack (J : GrothendieckTopology C) (B : C)
    (h : ∀ {S : C}, (S ⟶ B) → ∀ R : Sieve S, R ∈ J S → F.IsStackFor R.arrows) :
    (actualPseudofunctorOver F B).IsStack (J.over B) := by
  apply Pseudofunctor.IsStack.of_isStackFor
  intro S R hR
  obtain ⟨ι, X, f, hf⟩ := R.arrows.exists_eq_ofArrows
  have hgen : Sieve.ofArrows X f = R := by rw [Sieve.ofArrows, ← hf]; simp
  rw [hf, Pseudofunctor.isStackFor_ofArrows_iff]
  rw [J.mem_over_iff, ← hgen, Sieve.overEquiv_ofArrows] at hR
  have e := h S.hom _ hR
  rw [Sieve.ofArrows, Pseudofunctor.IsStackFor_generate_iff,
    Pseudofunctor.isStackFor_ofArrows_iff] at e
  exact ActualSliceDescent.equivalence F f

end WP.AlgebraicGeometry
