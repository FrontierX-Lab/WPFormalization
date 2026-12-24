import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSpanLimit

/-! Comparing an arbitrary point of a smooth forgotten fibre on both atlas charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Brody

open Tail Fibre.Position SepTree.Cutting
variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family P (F.onIndex i))
local notation "D₀" => Projection.model (stableSystem hr) Q i
local notation "L" => ComparisonChart.span (Landing.chart (F i))
local notation "o₀" x:max => LocalChart.point (FramedChart.coordinates (Q i)) x
local notation "o₁" y:max => LocalChart.point (FramedChart.coordinates (P (F.onIndex i))) y

theorem fixed_span {x : Model e} (hx : x ∈ (Q i).coordinates.domain)
    (a : Point (Q.curve i x).prestable.curve) (ha : a ≫ (Q.curve i x).prestable.projection = 𝟙 _)
    (b : Point (P.curve (F.onIndex i) (F.onChart i x)).prestable.curve)
    (hb : b = a ≫ (F.fixed i hx (𝟙 _)).contract) :
    ∃ z : Point (L).curve, z ≫ (L).projection = (F i).point x ∧
      z ≫ (L).toLeft = (a ≫ pullback.fst (G₀).prestable.projection (o₀ x)) ≫ (D₀).c ∧
      z ≫ (L).toRight = b ≫ pullback.fst (G₁).prestable.projection (o₁ (F.onChart i x)) := by
  let B := F.fixed i hx (𝟙 _)
  let p := (G₁).prestable.projection
  let y := o₁ (F.onChart i x)
  let w := (F i).point x
  have h : b ≫ pullback.snd p y = 𝟙 _ := by
    change b ≫ (P.curve (F.onIndex i) (F.onChart i x)).prestable.projection = _
    rw [hb,Category.assoc,B.over_base]
    exact ha
  have hy : (b ≫ pullback.fst p y) ≫ p = w ≫ (L).right := by
    rw [Category.assoc,pullback.condition,← Category.assoc,h,Category.id_comp,(F i).right _ hx]
    rfl
  let z := (L).rightCart.lift _ _ hy
  have hp : z ≫ (L).projection = w := (L).rightCart.lift_snd _ _ _
  have hz : z ≫ (L).toRight = b ≫ pullback.fst p y := (L).rightCart.lift_fst _ _ _
  refine ⟨z,hp,?_,hz⟩
  have hl : b ≫ B.previous = z ≫ (L).toLeft := by
    change b ≫ (𝟙 _ ≫ (F.contracted i hx).iso.inv) ≫ _ = _
    rw [Category.id_comp]
    exact reindexed_reverse (L) w ((F i).left _ hx) ((F i).right _ hx) b z
      (hp.trans ((congrArg (fun j => j ≫ w) h).trans (Category.id_comp w)).symm) hz.symm
  rw [← hl,hb,Category.assoc,B.square.w,← Category.assoc]
  rfl


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
