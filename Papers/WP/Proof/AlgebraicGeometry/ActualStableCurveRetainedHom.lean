import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveExpansionLifts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalEquivalence

/-! Recover all Cartesian arrows into a fixed marked family from the
universal-curve equivalence for its underlying stabilized family. -/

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

private abbrev T := retainPoint h
private abbrev Q := forgetPoint h

variable {F G : M g 1}

/-- The single target fibre equivalence suffices. The source may be over
a different and possibly nonseparated base. -/
theorem retainPoint_bijective_of_universal
    (HE : (universalPointFunctor h ((Q h).obj G)).IsEquivalence) :
    Function.Bijective (fun a : F ⟶ G => (T h).map a) := by
  let Y := (Q h).obj G
  let Z : markedOverCurve h Y := CostructuredArrow.mk (𝟙 Y)
  let P := universalPointFunctor h Y
  constructor
  · intro a b hab
    have hq : (Q h).map a = (Q h).map b := congrArg Subtype.val hab
    let X : markedOverCurve h Y := CostructuredArrow.mk ((Q h).map a)
    let i : X ⟶ Z := CostructuredArrow.homMk a (Category.comp_id _)
    let j : X ⟶ Z := CostructuredArrow.homMk b ((Category.comp_id _).trans hq.symm)
    have he : P.map i = P.map j := by
      apply ObjectProperty.hom_ext
      apply CostructuredArrow.hom_ext
      exact congrArg (fun k => k.val.baseMap) hab
    exact congrArg (fun k : X ⟶ Z => k.left) (P.map_injective he)
  · intro a
    let X : markedOverCurve h Y := CostructuredArrow.mk a.val
    have he : a.val.baseMap ≫ retainedTest h Y Z = retainedTest h Y X := by
      change a.val.baseMap ≫ ((T h).obj G).point ≫ 𝟙 _ =
        ((T h).obj F).point ≫ a.val.totalMap
      rw [Category.comp_id]
      exact a.property.symm
    let z : P.obj X ⟶ P.obj Z := ObjectProperty.homMk (Over.homMk a.val.baseMap he)
    let k : X ⟶ Z := P.preimage z
    refine ⟨k.left,Subtype.ext ?_⟩
    have hk : (Q h).map k.left ≫ 𝟙 Y = a.val := CostructuredArrow.w k
    exact (Category.comp_id ((Q h).map k.left)).symm.trans hk

end StableMarkedFamilyOver

namespace StableCurveWithSection

open StableMarkedFamilyOver

/-- Every Cartesian arrow between the actual sections, including sections
through nodes, lifts uniquely to the expansions. -/
theorem recoveredMap_bijective_of_universal {X Y : W g} [X.family.base.IsSeparated]
    [Y.family.base.IsSeparated]
    (HE : (universalPointFunctor h ((forgetPoint h).obj Y.expandSection)).IsEquivalence) :
    Function.Bijective (recoveredMap (X := X) (Y := Y) h) := by
  refine ⟨recoveredMap_injective h,?_⟩
  intro a
  obtain ⟨k,hk⟩ := (retainPoint_bijective_of_universal h (F := X.expandSection) HE).2
    ((X.recoverSection h).hom ≫ a ≫ (Y.recoverSection h).inv)
  refine ⟨k,?_⟩
  change (retainPoint h).map k = _ at hk
  simp only [recoveredMap,hk,Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]

end StableCurveWithSection

end WP.AlgebraicGeometry.MarkedCurves
