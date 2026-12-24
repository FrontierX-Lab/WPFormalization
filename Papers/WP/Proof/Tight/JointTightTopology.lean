import Papers.WP.Proof.Tight.JointTightPointLaw
import Papers.WP.Proof.Tight.JointTightDescriptor
import Papers.WP.Proof.Tight.JointTightFilledStable
import Papers.WP.Proof.Tight.JointTightGoodAxes

/-! The actual tight multicurve topology. Cut the marked surface at the axis
representatives, then forget the free boundary labels. The resulting graph
is stable and is well defined up to vertex relabelling and edge reversal. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightTopology
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

open TightDescriptor TightFilledStable TightGeometry

local notation "I₀" => jointGeometry.toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison (I₀) (h₀)
local notation "T₀" => actualCanonicalWPMulticurveTopology (I₀) (h₀)
variable {g p n k : ℕ}

def forget {D E : MulticurveCutData (p + n) k} (a : D.Isomorphism E) :
    (fill D).Isomorphism (fill E) where
  vertexEquiv := a.vertexEquiv
  flip := a.flip
  genus_eq := a.genus_eq
  cusp_eq i := a.cusp_eq (i.castAdd n)
  edge_eq := a.edge_eq

section Descriptor
variable (hg : Stable g (p + n))
local notation "S₀" => (W₀).typeData g (p + n) hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "l₀" => classicalLift (Deck (R₀).val) (R₀).val.property.2

def HasCut (w : Fin k → ReferenceUnorientedWord (R₀)) (D : MulticurveCutData p k) : Prop :=
  ∃ (u : Fin k → PSLAxis (R₀).val) (hu : IsSimpleCut (R₀).val u),
    (∀ i, referenceUnorientedWord (u i).deck = w i) ∧
    Nonempty ((fill (diagram hg u hu)).Isomorphism D)

set_option maxHeartbeats 1500000 in
-- The identity mapping class identifies the two ordered word systems.
theorem unique (w : Fin k → ReferenceUnorientedWord (R₀)) (D E : MulticurveCutData p k)
    (hD : HasCut hg w D) (hE : HasCut hg w E) : Nonempty (D.Isomorphism E) := by
  obtain ⟨u, hu, hw, ⟨I⟩⟩ := hD
  obtain ⟨v, hv, hz, ⟨J⟩⟩ := hE
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  have hh : (fun i => referenceWordClass (v i).deck) ∈
      MulAction.orbit (MappingClass (P₀) (S₀).markingGroup)
        (fun i => referenceWordClass (u i).deck) := by
    refine ⟨1, ?_⟩
    refine (one_smul (MappingClass (P₀) (S₀).markingGroup) _).trans ?_
    funext i
    exact (hw i).trans (hz i).symm
  have ht : Nonempty ((diagram hg u hu).Isomorphism (diagram hg v hv)) :=
    original_native_cut_isomorphism_of_reference_orbit (S₀) (l₀) u v hu hv hh
  obtain ⟨a⟩ := ht
  exact ⟨(I.symm.trans (forget a)).trans J⟩

set_option maxHeartbeats 1500000 in
-- Recover the geometric boundary generators on each nontrivial side.
theorem stable (u : Fin k → PSLAxis (R₀).val) (hu : IsSimpleCut (R₀).val u)
    (hv : Valid (P₀) u) (hs : Stable g p) :
    let D := fill (diagram hg u hu)
    ∀ c, Stable (D.genus c) (D.boundaryCount c) := by
  intro D c
  obtain ⟨_, hc, he⟩ := topological hg u hu
  by_cases hq : 2 ≤ (diagram hg u hu).components
  · obtain ⟨v, S, Q, j, hx, ht, ⟨E⟩⟩ := sides hg u hu hv c hq
    exact TightFilledStable.stable (diagram hg u hu) c v Q j ht hc hq E hx.1 hx.2.1 hx.2.2
  exact single D c hs he hq

end Descriptor

variable {L : Fin p → ℝ} {K : Fin n → ℝ}

def member (o : (T₀).Orbit g p k) (X : TightSurface jointGeometry g p n L K)
    (γ : Fin k → geodesics.Geodesic g p n L K X) : Prop :=
  geodesics.GoodTuple γ ∧
    HasCut (wpSlice_admissible X).1 (fun i => (γ i).val) ((T₀).cut o)

set_option maxHeartbeats 1600000 in
-- The ordinary cut classification applies once all free labels are removed.
theorem partition (X : TightSurface jointGeometry g p n L K)
    (γ : Fin k → geodesics.Geodesic g p n L K X) (hs : Stable g p)
    (h : geodesics.GoodTuple γ) : ∃! o : (T₀).Orbit g p k, member o X γ := by
  obtain ⟨u, hu, hw, hv⟩ := TightGoodAxes.exists_axes γ h
  let hg := (wpSlice_admissible X).1
  let D := fill (diagram hg u hu)
  obtain ⟨_, hc, he⟩ := topological hg u hu
  obtain ⟨o, ho⟩ := (T₀).cut_realizes D (stable hg u hu hv hs) hc he
  have hi : member o X γ := ⟨h, u, hu, hw, ho⟩
  refine ⟨o, hi, fun q hq => (T₀).cut_classifies q o ?_⟩
  exact unique hg _ _ _ hq.2 hi.2

def topology : TightMulticurveTopology jointGeometry jointTightRegions (H₀) geodesics where
  Orbit := (T₀).Orbit
  orbitFinite := (T₀).orbitFinite
  cut := (T₀).cut
  orbitMem := fun {g p k} o {n L K} X γ => member o X γ
  orbit_good := by
    intro g p k o n L K X γ h
    exact h.1
  orbit_partition := fun X γ hs h => partition X γ hs h
  cut_stable := (T₀).cut_stable
  cut_euler := (T₀).cut_euler
  cut_connected := (T₀).cut_connected
  cut_classifies := (T₀).cut_classifies
  cut_realizes _ := (T₀).cut_realizes

theorem orbit_iff (o : topology.Orbit g p k) (X : TightSurface jointGeometry g p n L K)
    (γ : Fin k → geodesics.Geodesic g p n L K X) :
    topology.orbitMem o X γ ↔ geodesics.GoodTuple γ ∧
      HasCut (wpSlice_admissible X).1 (fun i => (γ i).val) (topology.cut o) := Iff.rfl

end WP.V5.GenuineChildCut.TightTopology
end
