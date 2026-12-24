import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreExtractWeight

/-! The points contributing to a vertical slice and their exact comparison labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : LocalMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N} {h : e = d + 1}



theorem coordinates_bijective (h : e = d + 1) : Function.Bijective (coordinates h) := by
  let a : Fin (2 * d) ⊕ Fin (2 * 1) ≃ Fin (2 * e) :=
    finSumFinEquiv.trans (finCongr (by omega))
  exact (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * e) => ℝ) a).bijective.comp
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (2 * d) ⊕ Fin (2 * 1) => ℝ)).symm.bijective

namespace Blocks

variable {u : Cutoff Q} {v : Cutoff P} (A : Blocks F h u v)

def slice (x : RealModel d) (i : A.Item) (w : RealModel 1) :=
  (A.part i).fn (coordinates h (x,w))

def active (x : RealModel d) (i : A.Item) : Set (RealModel 1) :=
  {w | coordinates h (x,w) ∈ (A.part i).dom ∧ (A.part i).share (A.slice x i w) ≠ 0}

variable {x : RealModel d} {i : A.Item} {w : RealModel 1}

theorem measurable_active (x : RealModel d) (i : A.Item) : MeasurableSet (A.active x i) := by
  have hc : Measurable (fun w : RealModel 1 => coordinates h (x,w)) :=
    (coordinates_preserving h).measurable.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (A.slice x i) := (A.part i).measurable_fn.comp hc
  exact ((A.part i).measurable_dom.preimage hc).inter
    ((measurableSet_singleton (0 : ℝ≥0)).compl.preimage ((A.part i).measurable_share.comp hm))

theorem slice_injective (x : RealModel d) (i : A.Item) :
    Set.InjOn (A.slice x i) (A.active x i) := by
  intro y hy z hz he
  exact congrArg Prod.snd ((coordinates_bijective h).1
    ((A.part i).injective hy.1 hz.1 he))

theorem at_target (hw : w ∈ A.active x i) :
    (A.key i).move (F.onChart u.target (A.slice x i w)) = x :=
  ((A.labelled i _ hw.1).2.2.2.eq_of_nhds).trans (projection_coordinates h (x,w))

theorem location_first (hw : w ∈ A.active x i) :
    (A.location i (A.slice x i w)).1 = complexify d x := by
  rw [location,SheetKey.first,A.at_target hw]

end Blocks

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
