import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPairTrace

/-! Simultaneous conjugacy of the oriented pairs detects repeated normalized gaps. -/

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


theorem normalize {s t : representatives hG D.base D.interior W (L i)}
    {u : l.group} (hu : move hG u W = W) (ht : move hG u s.val.val = t.val.val) :
    s = t := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  exact normalized_unique hG D.base D.interior W (coreDomain_closed _) (coreDomain_convex _)
    (actual_boundary ρ) (actual_period ρ l D.base D.interior i (hL i)) s t hu ht

theorem edgeWord_injective : Function.Injective D.edgeWord := by
  intro e f hef
  obtain ⟨⟨a,b,h,h₁,h₂⟩,_⟩ := (D.exit_trace e).choose_spec
  obtain ⟨⟨a',b',h',h₁',h₂'⟩,_⟩ := (D.exit_trace f).choose_spec
  obtain ⟨d,ha,hb⟩ := label_eq.mp (h.trans (hef.trans h'.symm))
  apply Subtype.ext
  exact D.normalize (wall_translate ρ l h₁ h₁' ha) (wall_translate ρ l h₂ h₂' hb)

theorem bendWord_injective : Function.Injective D.bendWord := by
  intro e f hef
  obtain ⟨⟨a,b,h,h₁,h₂⟩,_⟩ := (D.bend_trace e).choose_spec
  obtain ⟨⟨a',b',h',h₁',h₂'⟩,_⟩ := (D.bend_trace f).choose_spec
  obtain ⟨d,ha,hb⟩ := label_eq.mp (h.trans (hef.trans h'.symm))
  have hd := wall_translate ρ l h₁ h₁' ha
  have hk : move hG (δ d)⁻¹ W = W := by
    simpa only [hd] using move_inv hG (δ d) W
  apply Subtype.ext
  refine D.normalize hd ?_
  rw [← h₂, ← h₂', hb, map_mul, map_mul, map_inv, move_mul, hk, move_mul]

end MarkedGaps

end WP.Geometry.HyperbolicGaps.Normal
