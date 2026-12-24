import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPairTurn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortRecover

/-! A short labelled pair forces the stabilizer to be trivial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

local notation "M" => SL(2, ℝ)
variable {Γ : Subgroup SL(2, ℝ)} {a b d : Γ} {P A B : SL(2, ℝ)}


open ComplexEtale ComplexEtale.Forget

open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open Physical.Holonomy.Goldman.Periods.Filling Surface.Realizable
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ hr
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "D₁" => Deck (Subtype.val (R₁))
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 1) (Collision.stable_succ hr)) 0)
local notation "Δ" => linearGroup (markedImage ρ)
local notation "L" => Surface.Realizable.lift ρ


open _root_.AlgebraicGeometry CategoryTheory Physical Surface
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.Geometry.Cohomology WP.V5.Local.Statements
open scoped Manifold ContDiff
local notation "S₁" => Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl)
local notation "c₁" => complexify (WP.dimension g (n + 1))


open Set MeasureTheory Physical.Surgery WP.V5.BoundaryRelabelProposal
open scoped ENNReal

local notation "π₀" => QuotientGroup.mk' (Subgroup.center SL(2, ℝ))

theorem short_witness (i j : Fin (n + 1))
    (hs : pairMoment i j (toModuli ρ) < turnRadius ^ 2 / 2) :
    ∃ d : D₁, pslConjugateOrInverse ((P₁).generator j) d ∧
      Brief hr ρ (d * (P₁).generator i) := by
  have hp := turnRadius_pos
  have hu : turnRadius ≤ 1 / 2 := min_le_left _ _
  obtain ⟨a,b,ha,hb,hn,hv⟩ := (pairMoment_lt i j ρ (by nlinarith :
    turnRadius ^ 2 / 2 ≤ 1)).mp hs
  have hz : 0 < physicalLength (ρ.val.hom (b * a)) := by
    refine lt_of_le_of_ne ?_ (Ne.symm hn)
    unfold physicalLength
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    exact dist_nonneg
  have h : Brief hr ρ (b * a) :=
    ⟨hz,(show physicalLength (ρ.val.hom (b * a)) ≤ turnRadius by nlinarith).trans
      (min_le_right _ _)⟩
  rcases labelled_signed (S := S₁) ha with hh|hh
  · obtain ⟨d,hd,h',_⟩ := at_root hr ρ i j _ _ hh hb h
    exact ⟨d,hd,h'⟩
  obtain ⟨d,hd,h',_⟩ := at_root hr ρ i j _ _ hh (labelled_inverse (S := S₁) hb)
    (brief_reverse hr ρ _ _ h)
  exact ⟨d,hd,h'⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
