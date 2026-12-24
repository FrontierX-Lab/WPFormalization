import Papers.WP.Proof.Topology.RationalFiniteNativeGraphHomology
import Papers.WP.Proof.Geometry.ActualCoreBoundaryOneSkeleton
import Papers.WP.Proof.Geometry.ActualFiniteVertexCycles

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides
open WP.Geometry.HyperbolicDirichlet

namespace WP.Topology.RationalActualCoreGraph

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ) (hf : OrbitSurface.area Γ univ ≠ ⊤)
variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
  actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
variable (havoid : ∀ i : ActualIdealIndex Γ o F hD,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (actualIdealForbidden Γ o F hD i))
variable (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
variable (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
  ⋃ i : ActualIdealIndex Γ o F hD,
    {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})




variable (γ : ActualIdealIndex Γ o F hD → Γ)
variable (hprim : ∀ i, γ i ∈ primitiveParabolics Γ)
variable (hform : ∀ i, WP.Geometry.HyperbolicMargulis.inFrame (P i) (γ i) =
  WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent (q i) ∨
  WP.Geometry.HyperbolicMargulis.inFrame (P i) (γ i) =
    -WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent (q i))
variable (hδe : δ < 1 / 8)


/-- Only the already constructed original graph data, with no homological comparison fields. -/
def nativeGraphData : RationalNativeGraph.Data (deepParabolicTruncation Γ δ)
    (ActualCoreZeroIndex Γ o F hD P q δ hq hδ hf) (ActualCoreEdgeIndex Γ o F hD hf) where
  carrier := actualCoreBoundaryImage Γ o δ
  vertex := actualCoreVertex Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
  arc := actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
  vertex_injective := actualCoreVertex_injective Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut
  arc_continuous := continuous_actualCoreNativeArc Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut
  endpoints := actualCoreNativeArc_endpoints Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut
  fibers := actualCoreNativeArc_fibers Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut
  avoids := actualCoreNativeArc_open_avoids_vertices Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut
  cover := actualCoreBoundary_native_cover Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut γ hprim hform hδe

/-- The original full-permutation relation on finite indices equals the restricted-permutation
relation. This identifies the two existing actual Vf quotients, rather than renaming a count. -/
def finiteVertexQuotientEquiv : Quotient (actualFiniteCornerCycleSetoid Γ o F hD hf) ≃
    actualFiniteVertexCycleClasses Γ hf o F hD :=
  Quotient.congrRight (fun i j => by
    change (actualVertexCycle Γ hf o F hD).SameCycle i j ↔
      (actualFiniteVertexPermutation Γ hf o F hD).SameCycle i j
    exact Equiv.Perm.sameCycle_subtypePerm.symm)

lemma finiteVertexQuotient_card : Nat.card (Quotient (actualFiniteCornerCycleSetoid Γ o F hD hf)) =
    actualFiniteVertexCycleCount Γ hf o F hD :=
  Nat.card_congr (finiteVertexQuotientEquiv Γ o F hD hf)

local instance : TopologicalSpace (ActualCoreEdgeIndex Γ o F hD hf) := ⊥
local instance : DiscreteTopology (ActualCoreEdgeIndex Γ o F hD hf) := ⟨rfl⟩

include P q hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe

/-- Every genuine singular homology group of the SAME B1 is finite dimensional. -/
theorem finite (n : ℕ) : Module.Finite ℚ
    (RationalHomology.group ↥(actualCoreBoundaryImage Γ o δ) n) := by
  exact RationalNativeGraph.finite
    (nativeGraphData Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe) n

/-- Higher singular vanishing follows from actual MV,
not from a bound on the dimensions of singular chains. -/
theorem higher_isZero (n : ℕ) : CategoryTheory.Limits.IsZero
    (RationalHomology.group ↥(actualCoreBoundaryImage Γ o δ) (n + 2)) := by
  exact RationalNativeGraph.higher_isZero
    (nativeGraphData Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe) n

/-- This Euler identity concerns the actual boundary IMAGE B1, which includes geodesic seams;
it is not a statement about the topological boundary or homology of the whole core. -/
theorem euler_identity :
    (Module.finrank ℚ (RationalHomology.group ↥(actualCoreBoundaryImage Γ o δ) 0) : ℤ) -
      Module.finrank ℚ (RationalHomology.group ↥(actualCoreBoundaryImage Γ o δ) 1) =
        (actualFiniteVertexCycleCount Γ hf o F hD : ℤ) - actualUnorientedEdgeCount Γ hf o F hD := by
  have he := RationalNativeGraph.euler_identity
    (nativeGraphData Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe)
  have hc := actualCoreBoundaryCW_card Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut γ hprim hform hδe
  change Nat.card (ActualCoreZeroIndex Γ o F hD P q δ hq hδ hf) = _ ∧
    Nat.card (ActualCoreEdgeIndex Γ o F hD hf) = _ at hc
  rw [finiteVertexQuotient_card Γ o F hD hf] at hc
  change (Module.finrank ℚ (RationalHomology.group ↥(actualCoreBoundaryImage Γ o δ) 0) : ℤ) -
    Module.finrank ℚ (RationalHomology.group ↥(actualCoreBoundaryImage Γ o δ) 1) =
      (Nat.card (ActualCoreZeroIndex Γ o F hD P q δ hq hδ hf) : ℤ) -
        Nat.card (ActualCoreEdgeIndex Γ o F hD hf) at he
  rw [hc.1, hc.2] at he
  push_cast at he
  linarith

end WP.Topology.RationalActualCoreGraph
