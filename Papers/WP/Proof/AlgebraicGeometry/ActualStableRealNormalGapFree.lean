import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalFreeAction

/-! Both types of oriented gaps have fixed-point-free stabilizer actions. -/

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


open BasedPair
namespace MarkedGaps
variable {ρ l hL i} (D : MarkedGaps ρ l hL i)
local notation "W" => cuffWall ρ i (hL i)
local notation "V" => Label (Deck R.val)



open OrderTrace

local notation "Rep" => representatives hG D.base D.interior W (L i)

open WP.V5.Local.WPSource
variable (M : GeometricMarkingGroup P)

variable (Y : BorderedWP.InversePrecompositionAction P L M)

theorem edge_free (e : D.Edge) (v : MappingClass P M) (hv : v • D.edgeCode e = D.edgeCode e)
    (hf : Y.action.smul v (BorderedWP.toMarkedClass ρ) = BorderedWP.toMarkedClass ρ) :
    v = 1 := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨a,b,h,h₁,h₂⟩ := (D.signed_edge e).choose_spec.1
  rw [← show BasedPair.label a b = D.edgeCode e from h] at hv
  obtain ⟨x,hx,hb⟩ := h₂
  have hn : (W) ≠ move hG (δ b) W := (root_free hG D.base D.interior _
    (actual_boundary ρ) hb (neg_ne_zero.mpr hx.1.ne') W
      (awake.ne hG D.base D.interior W e.val.val).symm).symm
  exact class_one ρ l D.base D.interior M Y h₁ hn v hv hf

theorem bend_free (e : D.Bend) (v : MappingClass P M) (hv : v • D.bendCode e = D.bendCode e)
    (hf : Y.action.smul v (BorderedWP.toMarkedClass ρ) = BorderedWP.toMarkedClass ρ) :
    v = 1 := by
  obtain ⟨a,b,h,h₁,h₂,_⟩ := D.bend_inner e
  rw [← h] at hv
  exact class_one ρ l D.base D.interior M Y h₁ (awake.ne hG D.base D.interior W ⟨_,h₂⟩) v hv hf
end MarkedGaps

end WP.Geometry.HyperbolicGaps.Normal
