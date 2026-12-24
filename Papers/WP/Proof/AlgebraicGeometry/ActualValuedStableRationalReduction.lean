import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalFieldReduction

/-! Separating a stable rational tree along its attaching points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


open WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine RationalTree TopologicalSpace
open Scheme.IdealSheafData

variable [IsAlgClosed K] {V : Type} [CommRing V] [Algebra V K]

/-- All stable rational curves over the algebraically closed generic field
extend once arbitrary marked lines extend and the last-section gluing law holds. -/
theorem stable_extension (hl : LineCase (Extends V K)) (hg : Glue (Extends V K))
    (F : StableMarkedCurveFamily (k) 0 n) :
    Extends V K n F.prestable.curve F.prestable.projection F.prestable.marks := by
  let p := F.prestable.projection
  let g := 𝟙 (k)
  let q := pullback.snd p g
  let s := fibreMarks F.prestable g
  let : GeometricallyConnected p := F.prestable.connected
  let : GeometricallyReduced p := F.prestable.reduced
  let : ConnectedSpace ↥(pullback p g) :=
    GeometricallyConnected.geometrically_connectedSpace g _ _ (IsPullback.of_hasPullback _ _)
  let : IsReduced (pullback p g) :=
    GeometricallyReduced.geometrically_isReduced g _ _ (IsPullback.of_hasPullback _ _)
  let : Finite (MarkedFamilyIso q q s s) := F.stable K g
  let G := cartesianStableFamily F g
  have hE : Extends V K n _ q s := field_extension (F.prestable.geometricFibres K g)
    G.prestable.section_eq G.prestable.disjoint
    (fun i => actualStableMark_smoothAt_overField G i (groundPoint K)) hl hg
  let e := (asIso (pullback.fst p g)).symm
  apply Extends.iso hE e
  · apply (cancel_epi e.inv).mp
    rw [Iso.inv_hom_id_assoc]
    change pullback.snd p (𝟙 _) = pullback.fst p (𝟙 _) ≫ p
    rw [pullback.condition, Category.comp_id]
  intro j
  apply (cancel_mono e.inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (Category.id_comp _).symm.trans
    (cartesianMarks_fst p g F.prestable.marks F.prestable.section_eq j).symm

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
