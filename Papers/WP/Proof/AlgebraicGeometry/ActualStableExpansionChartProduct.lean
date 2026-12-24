import Papers.WP.Proof.AlgebraicGeometry.ActualStableChartProduct
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalGlobalLift

/-! The actual expansion of the diagonal carries the product of unmarked
families to the marked product with the very same comparison scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g : ℕ} (h : 2 < 2 * g) (Y : M g 0) [Y.base.IsSeparated]

private abbrev D := diagonalExpansion h Y
private abbrev F := forgetPoint h

/-- Maps from an actual one-marked family to the expanded diagonal correspond
bijectively to maps of its stabilization to the original family. -/
theorem diagonalExpansion_unique_lift {X : M g 1} (a : (F h).obj X ⟶ Y) :
    ∃! b : X ⟶ (D h Y).left, (F h).map b ≫ (D h Y).hom = a := by
  let Z : markedOverCurve h Y := CostructuredArrow.mk a
  obtain ⟨m⟩ := diagonalExpansionImage_all h Y Z
  refine ⟨m.left, CostructuredArrow.w m, ?_⟩
  intro b hb
  let u : Z ⟶ D h Y := CostructuredArrow.homMk b hb
  exact congrArg (fun k : Z ⟶ D h Y => k.left) (diagonalExpansion_unique h Y u m)

variable {X : M g 1} {A : M g 0} (a : A ⟶ (F h).obj X) (b : A ⟶ Y)
private abbrev L := X.pullMap a.baseMap

private theorem produce {t : (F h).obj (X.pull a.baseMap) ⟶ A}
    (ht : t.baseMap = 𝟙 A.base) (he : t ≫ a = (F h).map (L h a))
    (hp : isChartProduct a b) (r : X.pull a.baseMap ⟶ (D h Y).left)
    (hr : (F h).map r ≫ (D h Y).hom = t ≫ b) : isChartProduct (L h a) r := by
  intro Z f k
  obtain ⟨u, ⟨hu, hv⟩, uniq⟩ := hp ((F h).map f) ((F h).map k ≫ (D h Y).hom)
  obtain ⟨m, ⟨hm, hm'⟩, hmuniq⟩ := lift_unique f (L h a) u.baseMap (congrArg Arrow.baseMap hu)
  have hd : (F h).map m ≫ t = u := by
    apply (lift_unique ((F h).map f) a u.baseMap (congrArg Arrow.baseMap hu)).unique _ ⟨rfl, hu⟩
    refine ⟨?_, ?_⟩
    · change m.baseMap ≫ t.baseMap = _
      rw [ht]
      exact (Category.comp_id m.baseMap).trans hm
    · rw [Category.assoc, he, ← Functor.map_comp, hm']
  have hr' : m ≫ r = k := by
    apply (diagonalExpansion_unique_lift h Y ((F h).map k ≫ (D h Y).hom)).unique _ rfl
    rw [Functor.map_comp, Category.assoc, hr, ← Category.assoc, hd, hv]
  refine ⟨m, ⟨hm', hr'⟩, ?_⟩
  rintro l ⟨hl, hl'⟩
  have hl'' : (F h).map l ≫ t = u := by
    apply uniq
    constructor
    · rw [Category.assoc, he, ← Functor.map_comp, hl]
    · rw [Category.assoc, ← hr, ← Category.assoc, ← Functor.map_comp, hl']
  have hb : l.baseMap ≫ t.baseMap = u.baseMap := congrArg Arrow.baseMap hl''
  rw [ht] at hb
  exact hmuniq l ⟨(Category.comp_id l.baseMap).symm.trans hb, hl⟩

/-- On the level of charts the comparison with the expanded diagonal
has the same parameter and map to the test as the unmarked comparison. -/
theorem chartProduct_diagonalExpansion (hp : isChartProduct a b) :
    ∃ r : X.pull a.baseMap ⟶ (D h Y).left,
      isChartProduct (L h a) r ∧ r.baseMap ≫ Y.family.prestable.projection = b.baseMap := by
  obtain ⟨t, ⟨ht, he⟩, _⟩ := lift_unique ((F h).map (L h a)) a (𝟙 A.base)
    (Category.id_comp _)
  obtain ⟨r, hr, _⟩ := diagonalExpansion_unique_lift h Y (t ≫ b)
  refine ⟨r, produce h Y a b ht he hp r hr, ?_⟩
  have hl : (D h Y).hom.baseMap = Y.family.prestable.projection := by
    have e := retainedTest_over h Y (D h Y)
    rw [show retainedTest h Y (D h Y) = 𝟙 _ from diagonalExpansion_test h Y] at e
    exact e.symm.trans (Category.id_comp _)
  have H : r.baseMap ≫ (D h Y).hom.baseMap = t.baseMap ≫ b.baseMap :=
    congrArg Arrow.baseMap hr
  rw [ht] at H
  exact (congrArg (r.baseMap ≫ ·) hl.symm).trans (H.trans (Category.id_comp b.baseMap))

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
