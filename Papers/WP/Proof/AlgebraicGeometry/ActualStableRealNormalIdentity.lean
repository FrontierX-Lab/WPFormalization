import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalKernel

/-! Pointwise normal-ray summation by active deck orbits on each positive marked surface. -/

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

theorem actual_identity (hL : ∀ i, 0 < L i) (o : ℍ) (ho : o ∈ interior C) (i : Fin n) :
    (∑' j : representatives hG o ho (cuffWall ρ i (hL i)) (L i),
      reading hG o ho (cuffWall ρ i (hL i)) j) = ENNReal.ofReal (L i) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let W := cuffWall ρ i (hL i)
  have hc := coreDomain_closed (Deck Γ)
  have hv := coreDomain_convex (Deck Γ)
  have hb := actual_boundary ρ
  have hx := actual_period ρ l o ho i (hL i)
  exact (tsum_congr (reading_eq hG o ho W hc hv hb hx)).trans
    (active_sum hG o ho W hc hv hb hx (actual_active ρ l hL o ho i))

theorem pointwise (hL : ∀ i, 0 < L i) (i : Fin n) :
    ∃ (o : ℍ) (ho : o ∈ interior C),
      (∑' j : representatives hG o ho (cuffWall ρ i (hL i)) (L i),
        reading hG o ho (cuffWall ρ i (hL i)) j) = ENNReal.ofReal (L i) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  have hFG := WP.V5.SignedWPPointGap.markedImage_fg_of_reference P L ρ
    (WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated R.val
      R.property.2)
  have hNC := WP.V5.SignedWPPointGap.markedImage_noncyclic_of_reference P L ρ
    (deck_not_isCyclic_of_finite_area R.val R.property.2)
  obtain ⟨o, ho⟩ := (WP.V5.Stage1.FGCore.Classical.finitelyGenerated_core_geometry
    (Deck Γ) l hFG hNC).1
  exact ⟨o, ho, actual_identity ρ l hL o ho i⟩

end WP.Geometry.HyperbolicGaps.Normal
