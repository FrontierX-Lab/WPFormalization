import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingCartesian

/-! Faithfulness and functoriality of the ordered clutching map. -/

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

theorem Join.map_unique (w : Cartesian f J.family K.family)
    (hi : J.i ≫ w.total = u.total ≫ K.i) (hj : J.j ≫ w.total = v.total ≫ K.j) :
    w = J.map K u v := by
  let _ := chart_reduced J.family
  exact Cartesian.ext (J.pushout.hom_ext (hi.trans (J.map_i K u v).symm)
    (hj.trans (J.map_j K u v).symm))

theorem Join.map_id : J.map J (Cartesian.id A) (Cartesian.id B) = Cartesian.id J.family := by
  symm
  apply J.map_unique
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem Join.faithful {u' : Cartesian f A C} {v' : Cartesian f B D}
    (he : J.map K u v = J.map K u' v') : u = u' ∧ v = v' := by
  constructor
  · apply Cartesian.ext
    apply (cancel_mono K.i).mp
    rw [← J.map_i K u v,← J.map_i K u' v',he]
  apply Cartesian.ext
  apply (cancel_mono K.j).mp
  rw [← J.map_j K u v,← J.map_j K u' v',he]

variable [IsAffine T] [IsReduced T] [IsLocallyNoetherian T]
    {E : StableMarkedCurveFamily U g (m + 1)} {F : StableMarkedCurveFamily U h (n + 1)}
    (L : Join E F) {q : T ⟶ U} (a : Cartesian q C E) (b : Cartesian q D F)

theorem Join.map_comp : (J.map K u v).comp (K.map L a b) =
    J.map L (u.comp a) (v.comp b) := by
  apply J.map_unique
  · simp only [Cartesian.comp,← Category.assoc,J.map_i]
    rw [Category.assoc, K.map_i,Category.assoc]
  simp only [Cartesian.comp,← Category.assoc,J.map_j]
  rw [Category.assoc, K.map_j,Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
