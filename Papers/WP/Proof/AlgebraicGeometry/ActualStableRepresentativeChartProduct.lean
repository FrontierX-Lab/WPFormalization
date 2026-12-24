import Papers.WP.Proof.AlgebraicGeometry.ActualStableForgetPointRepresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableChartProduct

/-! Comparison products with a relative representative, on possibly nonseparated bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver S g n
private abbrev W (g : ℕ) := StableCurveWithSection S g

variable {g : ℕ} (h : 2 < 2 * g)

namespace StableMarkedFamilyOver

private abbrev D := forgetPointRepresentativeFunctor h
private abbrev F := forgetPoint h
private abbrev adj := forgetPointAdjunction h

variable {A B P : M g 0} {X : M g 1}

/-- Products of unmarked families are carried to products of the marked representatives. -/
theorem chartProduct_representatives {a : P ⟶ A} {b : P ⟶ B} (hp : isChartProduct a b) :
    isChartProduct ((D h).map a) ((D h).map b) := by
  intro Z f k
  let E := (adj h).homEquiv
  obtain ⟨u,⟨hu,hv⟩,uniq⟩ := hp ((E Z A).symm f) ((E Z B).symm k)
  refine ⟨E Z P u,⟨?_,?_⟩,?_⟩
  · exact ((adj h).homEquiv_naturality_right u a).symm.trans
      ((congrArg (E Z A) hu).trans ((E Z A).apply_symm_apply f))
  · exact ((adj h).homEquiv_naturality_right u b).symm.trans
      ((congrArg (E Z B) hv).trans ((E Z B).apply_symm_apply k))
  · rintro m ⟨hm,hn⟩
    apply (E Z P).symm.injective
    rw [Equiv.symm_apply_apply]
    exact uniq _ ⟨((adj h).homEquiv_naturality_right_symm m a).symm.trans
      (congrArg (E Z A).symm hm), ((adj h).homEquiv_naturality_right_symm m b).symm.trans
      (congrArg (E Z B).symm hn)⟩

/-- The comparison of one marked family against the universal marked family on B
uses exactly the comparison scheme of its stabilization against B. -/
theorem chartProduct_forgetPointRepresentative (a : A ⟶ (F h).obj X) (b : A ⟶ B)
    (hp : isChartProduct a b) :
    ∃ r : X.pull a.baseMap ⟶ (D h).obj B, isChartProduct (X.pullMap a.baseMap) r ∧
      r.baseMap ≫ B.family.prestable.projection = b.baseMap := by
  let L := X.pullMap a.baseMap
  obtain ⟨t,⟨ht,he⟩,_⟩ := lift_unique ((F h).map L) a (𝟙 A.base) (Category.id_comp _)
  let E := (adj h).homEquiv
  let r := E (X.pull a.baseMap) B (t ≫ b)
  refine ⟨r,?_,?_⟩
  · intro Z f k
    obtain ⟨u, ⟨hu,hv⟩, uniq⟩ := hp ((F h).map f) ((E Z B).symm k)
    obtain ⟨m, ⟨hm,hm'⟩, hmuniq⟩ := lift_unique f L u.baseMap (congrArg Arrow.baseMap hu)
    have hd : (F h).map m ≫ t = u := by
      apply (lift_unique ((F h).map f) a u.baseMap (congrArg Arrow.baseMap hu)).unique _ ⟨rfl,hu⟩
      refine ⟨?_,?_⟩
      · change m.baseMap ≫ t.baseMap = _
        rw [ht]
        exact (Category.comp_id m.baseMap).trans hm
      · rw [Category.assoc, he, ← Functor.map_comp, hm']
    have hr : m ≫ r = k := by
      apply (E Z B).symm.injective
      rw [show (E Z B).symm (m ≫ r) = (F h).map m ≫ (t ≫ b) from
        ((adj h).homEquiv_naturality_left_symm m r).trans
          (congrArg ((F h).map m ≫ ·) ((E _ B).symm_apply_apply _))]
      rw [← Category.assoc, hd, hv]
    refine ⟨m,⟨hm',hr⟩,?_⟩
    rintro l ⟨hl,hl'⟩
    have hl'' : (F h).map l ≫ t = u := by
      apply uniq
      constructor
      · rw [Category.assoc,he,← Functor.map_comp,hl]
      · rw [Category.assoc,← hl']
        exact (congrArg ((F h).map l ≫ ·) ((E _ B).symm_apply_apply (t ≫ b)).symm).trans
          ((adj h).homEquiv_naturality_left_symm l r).symm
    have hb : l.baseMap ≫ t.baseMap = u.baseMap := congrArg Arrow.baseMap hl''
    rw [ht] at hb
    exact hmuniq l ⟨(Category.comp_id l.baseMap).symm.trans hb,hl⟩
  · have hb : (F h).map r ≫ (forgetPointRepresentative h B).hom = t ≫ b :=
      by
        have hE := (E _ B).symm_apply_apply (t ≫ b)
        change (F h).map r ≫ ((F h).map (𝟙 _) ≫ (forgetPointRepresentative h B).hom) =
          t ≫ b at hE
        rwa [(F h).map_id, Category.id_comp] at hE
    have hu : r.baseMap ≫ (forgetPointRepresentative h B).hom.baseMap =
        t.baseMap ≫ b.baseMap := congrArg Arrow.baseMap hb
    rw [forgetPointRepresentative_projection,ht] at hu
    exact hu.trans (Category.id_comp _)

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves
