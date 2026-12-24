import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingArrowSides
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailSplit

/-! The two ordered components and the marked sections on any base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open Contract
variable {S T U : Scheme.{0}} {g h m n : ℕ}
    {A : StableMarkedCurveFamily S g (m + 1)} {B : StableMarkedCurveFamily S h (n + 1)}
    {C : StableMarkedCurveFamily T g (m + 1)} {D : StableMarkedCurveFamily T h (n + 1)}

open SepTree.Cutting

variable (K : Join C D) (f : S ⟶ T)

def Join.pull : Join (cartesianStableFamily C f) (cartesianStableFamily D f) where
  family := cartesianStableFamily K.family f
  i := fibreMap f K.i K.hi
  j := fibreMap f K.j K.hj
  hi := fibreMap_snd _ _ _
  hj := fibreMap_snd _ _ _
  first := (Detach.cover (C.prestable.section_eq _) (D.prestable.section_eq _)
    K.hi K.hj K.meet K.cover f).1
  second := (Detach.cover (C.prestable.section_eq _) (D.prestable.section_eq _)
    K.hi K.hj K.meet K.cover f).2.1
  meet := (Detach.cover (C.prestable.section_eq _) (D.prestable.section_eq _)
    K.hi K.hj K.meet K.cover f).2.2.1
  cover := (Detach.cover (C.prestable.section_eq _) (D.prestable.section_eq _)
    K.hi K.hj K.meet K.cover f).2.2.2
  left t := (ComplexEtale.Forget.Tail.fibre_mark K.hi (K.left t).symm f).symm
  right t := (ComplexEtale.Forget.Tail.fibre_mark K.hj (K.right t).symm f).symm

variable [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]

theorem Join.pulled_pushout : IsPushout
    ((cartesianStableFamily C f).prestable.marks (Fin.last m))
    ((cartesianStableFamily D f).prestable.marks (Fin.last n))
    (fibreMap f K.i K.hi) (fibreMap f K.j K.hj) := by
  let _ := chart_reduced (K.pull f).family
  exact (K.pull f).pushout

theorem arrow_id :
    arrow K K (𝟙 (cartesianStableFamily C f)) (𝟙 (cartesianStableFamily D f)) = 𝟙 _ := by
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply (K.pulled_pushout f).hom_ext
  · rw [arrow_i]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  rw [arrow_j]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem arrow_comp {E : StableMarkedCurveFamily U g (m + 1)}
    {F : StableMarkedCurveFamily U h (n + 1)} (L : Join E F)
    {V : Scheme.{0}} {A : StableMarkedCurveFamily V g (m + 1)}
    {B : StableMarkedCurveFamily V h (n + 1)} (J : Join A B)
    {q : S ⟶ U} {p : S ⟶ V}
    (e : cartesianStableFamily C f ⟶ cartesianStableFamily E q)
    (a : cartesianStableFamily D f ⟶ cartesianStableFamily F q)
    (u : cartesianStableFamily E q ⟶ cartesianStableFamily A p)
    (v : cartesianStableFamily F q ⟶ cartesianStableFamily B p) :
    arrow K L e a ≫ arrow L J u v = arrow K J (e ≫ u) (a ≫ v) := by
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply (K.pulled_pushout f).hom_ext
  · change _ ≫ (arrow K L e a).iso.hom ≫ (arrow L J u v).iso.hom = _
    rw [← Category.assoc,arrow_i,Category.assoc,arrow_i,arrow_i]
    exact (Category.assoc _ _ _).symm
  change _ ≫ (arrow K L e a).iso.hom ≫ (arrow L J u v).iso.hom = _
  rw [← Category.assoc,arrow_j,Category.assoc,arrow_j,arrow_j]
  exact (Category.assoc _ _ _).symm

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
