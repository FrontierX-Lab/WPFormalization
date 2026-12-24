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

theorem signed_trace {B : M} {s : ℝ} (h : B = unipotent s ∨ B = -unipotent s) :
    |Matrix.trace B.val| = 2 := by
  rcases h with rfl|rfl <;> norm_num [Matrix.trace_fin_two,unipotent]

theorem frame_identity {U D A B : M} (ha : inFrame U A = unipotent 1 ∨
    inFrame U A = -unipotent 1) (hb : 2 < |Matrix.trace B.val|)
    (hA : Commute A D) (h₂ : Commute D B) : π₀ D = 1 := by
  have h (X Y : M) (h' : Commute X Y) : Commute (inFrame U X) (inFrame U Y) := by
    rw [Commute,SemiconjBy,inFrame,inFrame]
    calc
      _ = U⁻¹ * (X * Y) * U := by group
      _ = _ := by rw [h'.eq]; group
  obtain ⟨s,hs⟩ := signed_unipotent_of_commute_signed _ _ 1 one_ne_zero ha (h _ _ hA)
  by_cases hz : s = 0
  · have ht : unipotent s = 1 := by
      subst s
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [unipotent]
    rw [ht] at hs
    exact scalar_project (W := U) hs
  obtain ⟨t,ht⟩ := signed_unipotent_of_commute_signed _ _ s hz hs (h _ _ h₂)
  have hv := signed_trace ht
  rw [trace_inFrame] at hv
  exact (hb.ne hv.symm).elim

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
