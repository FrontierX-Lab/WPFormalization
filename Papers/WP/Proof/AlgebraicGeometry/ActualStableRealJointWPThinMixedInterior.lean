import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedSimple

/-! Extract the reference group statement before evaluating the metric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped _root_.Topology ContDiff ENNReal
open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Surface
open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
open Surface.Realizable
open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
open Brody
open Tail Fibre.Position SepTree.Cutting
variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Index (families (stable_succ h)))
local notation "h₁" => stable_succ h
local notation "F" => Drop.forget h
local notation "Q" => Drop.source h
local notation "W₀" => domains h
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "Y₁" x:max => Pieces.curve (domains h₁) i x
local notation "Y₀" y:max => Pieces.curve W₀ idx y
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
attribute [local instance] PointedPrestableFamily.proper
local notation "V" => RealModel (WP.dimension g (n + 1))
local notation "β" => Deck (Subtype.val R₁)
open WP.V5.Local.WeilPetersson
open Axial Axial.AxisClassification Axial.Classification
open WP.Geometry.HyperbolicGaps.Normal
open Leading.Fixed Leading.Fixed.Trinion.Walk
namespace Mixed
local notation "surface₁" => (Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl))
theorem deck_pair {y : V} (hy : c₁ y ∈ (Q i).coordinates.domain) (t : Fin n) (ρ : Raw)
    [Smooth (Y₁(c₁ y)).prestable.projection] (e : UniformizedBy h₁ (Y₁(c₁ y)) ρ)
    (a b : β) (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (hb : pslConjugateOrInverse ((P₁).generator t.succ) b) :
    InteriorWord (surface₁) (b * a) ∧ ∀ d : β, ∀ k : ℕ, 2 ≤ k → d ^ k ≠ b * a := by
  let B := (F).fixed i hy (𝟙 _)
  let _ : Smooth B.source.prestable.projection :=
    ‹Smooth (Y₁(c₁ y)).prestable.projection›
  let _ := smooth_contract_iso h B
  let _ : Smooth (Y₀(m₀ (c₁ y))).prestable.projection := by
    have hm : (Y₀(m₀ (c₁ y))).prestable.projection =
        inv B.contract ≫ B.source.prestable.projection := by
      rw [← B.over_base,IsIso.inv_hom_id_assoc]
    rw [hm]
    infer_instance
  exact pair_primitive h B e t a b ha hb

end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
