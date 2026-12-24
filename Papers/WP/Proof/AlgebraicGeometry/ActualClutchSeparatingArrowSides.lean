import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingArrowUnit

/-! The global glue comparison restricts to the two component arrows on every test. -/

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

variable (J : Join A B) (K : Join C D) {f : S ⟶ T}
    (u : Cartesian f A C) (v : Cartesian f B D)
    [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]
open SepTree.Cutting

theorem Join.compare_i :
    J.i ≫ (J.map K u v).compare.iso.hom =
      u.compare.iso.hom ≫ fibreMap f K.i K.hi := by
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,fibreMap_fst,← Category.assoc u.compare.iso.hom]
    exact (congrArg (J.i ≫ ·) (J.map K u v).square.isoPullback_hom_fst).trans
      ((J.map_i K u v).trans (congrArg (· ≫ K.i) u.square.isoPullback_hom_fst.symm))
  rw [Category.assoc,Category.assoc,fibreMap_snd]
  exact (congrArg (J.i ≫ ·) (J.map K u v).square.isoPullback_hom_snd).trans
    (J.hi.trans u.square.isoPullback_hom_snd.symm)

theorem Join.compare_j :
    J.j ≫ (J.map K u v).compare.iso.hom =
      v.compare.iso.hom ≫ fibreMap f K.j K.hj := by
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,fibreMap_fst,← Category.assoc v.compare.iso.hom]
    exact (congrArg (J.j ≫ ·) (J.map K u v).square.isoPullback_hom_fst).trans
      ((J.map_j K u v).trans (congrArg (· ≫ K.j) v.square.isoPullback_hom_fst.symm))
  rw [Category.assoc,Category.assoc,fibreMap_snd]
  exact (congrArg (J.j ≫ ·) (J.map K u v).square.isoPullback_hom_snd).trans
    (J.hj.trans v.square.isoPullback_hom_snd.symm)

variable {E : StableMarkedCurveFamily U g (m + 1)} {F : StableMarkedCurveFamily U h (n + 1)}
    (L : Join E F) {q : S ⟶ U}
    (e : cartesianStableFamily C f ⟶ cartesianStableFamily E q)
    (a : cartesianStableFamily D f ⟶ cartesianStableFamily F q)

theorem arrow_i :
    fibreMap f K.i K.hi ≫ (arrow K L e a).iso.hom = e.iso.hom ≫ fibreMap q L.i L.hi := by
  let G := join (cartesianStableFamily C f) (cartesianStableFamily D f)
  let X := (G.map K (.pull C f) (.pull D f)).compare
  let Y := (G.map L (.ofIso e) (.ofIso a)).compare
  have hx : G.i ≫ X.iso.hom = fibreMap f K.i K.hi := by
    unfold X
    rw [Join.compare_i,Cartesian.compare_pull]
    exact Category.id_comp _
  change fibreMap f K.i K.hi ≫ X.iso.inv ≫ Y.iso.hom = _
  rw [← hx,Category.assoc,Iso.hom_inv_id_assoc]
  unfold Y
  rw [Join.compare_i,Cartesian.compare_ofIso]

theorem arrow_j :
    fibreMap f K.j K.hj ≫ (arrow K L e a).iso.hom = a.iso.hom ≫ fibreMap q L.j L.hj := by
  let G := join (cartesianStableFamily C f) (cartesianStableFamily D f)
  let X := (G.map K (.pull C f) (.pull D f)).compare
  let Y := (G.map L (.ofIso e) (.ofIso a)).compare
  have hx : G.j ≫ X.iso.hom = fibreMap f K.j K.hj := by
    unfold X
    rw [Join.compare_j,Cartesian.compare_pull]
    exact Category.id_comp _
  change fibreMap f K.j K.hj ≫ X.iso.inv ≫ Y.iso.hom = _
  rw [← hx,Category.assoc,Iso.hom_inv_id_assoc]
  unfold Y
  rw [Join.compare_j,Cartesian.compare_ofIso]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
