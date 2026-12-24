import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalMarkedGaps

/-! The actual pointwise marked McShane identity with two types of physical length terms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut

namespace MarkedGaps
variable {ρ l hL i} (D : MarkedGaps ρ l hL i)
local notation "W" => cuffWall ρ i (hL i)

abbrev Edge := exits hG D.base D.interior W (L i)
abbrev Bend := D.scheme.Interior

def destination (e : D.Edge) := D.label e.val.val.val
def waist (e : D.Edge) := D.scheme.widthOf e
def pair (e : D.Bend) := D.scheme.pairOf e

theorem other (e : D.Edge) : D.destination e ≠ i := by
  intro h
  obtain ⟨a, ha⟩ := D.cuff e.val.val.val
  change D.label e.val.val.val = i at h
  rw [h] at ha
  exact e.property ⟨a, ha.symm⟩

theorem label_period (j : BoundaryWall C) :
    period D.base D.interior j l.group (L (D.label j)) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨a, ha⟩ := D.cuff j
  have hp := period_moved hG D.base D.interior _
    (actual_period ρ l D.base D.interior (D.label j) (hL _)) a
  rw [← ha] at hp
  exact hp

theorem waist_geodesic (e : D.Edge) : geodesic ρ (D.waist e) := by
  have hx := actual_period ρ l D.base D.interior i (hL i)
  obtain ⟨g, _, hg, _⟩ := frame_period hG D.base D.interior W
    (D.scheme.signed e) (D.label_period e.val.val.val)
  exact (adjacent_geodesics ρ l hL D.base D.interior W hx (D.scheme.external e).signs hg).2

theorem pair_geodesic (e : D.Bend) :
    geodesic ρ (D.pair e).1 ∧ geodesic ρ (D.pair e).2 := by
  have hx := actual_period ρ l D.base D.interior i (hL i)
  obtain ⟨ha, _, _, hg⟩ := D.scheme.internal e
  exact adjacent_geodesics ρ l hL D.base D.interior W hx ha.signs hg

theorem mcshane :
    (∑' e : D.Edge, ENNReal.ofReal (fourMarkedBoundaryGap (L i) (L (D.destination e))
      (D.waist e))) + (2 : ℝ≥0∞)⁻¹ *
    (∑' e : D.Bend, ENNReal.ofReal (fourMarkedBoundaryGap (L i) 0
      ((D.pair e).1 + (D.pair e).2))) = ENNReal.ofReal (L i) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  exact D.scheme.sum (coreDomain_closed _) (coreDomain_convex _) (actual_boundary ρ)
    (actual_period ρ l D.base D.interior i (hL i)) (actual_active ρ l hL D.base D.interior i)

end MarkedGaps

end WP.Geometry.HyperbolicGaps.Normal
