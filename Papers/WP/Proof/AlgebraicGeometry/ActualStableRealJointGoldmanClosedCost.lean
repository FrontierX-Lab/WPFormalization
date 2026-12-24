import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedCompare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedHalfSum

/-! Full sums of edge contributions coincide, and uncut edges contribute zero. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Stage1.FermiCollar
open scoped Pointwise
open WP.V5.CutFillingNonsimple
namespace Shore

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (P₀ : PeripheralSystem R.val 0)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
set_option quotPrecheck false
local notation "v[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group F (v[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion R l F (z[c]) (Γ[c]) (m[c]) rfl


local notation "vS[" s "]" => OppositeRegluing.sideDeck l.group κ hi hs hd hf β (s).1 (s).2
local notation "wS[" s "]" => l.equivalence (cutLiftGenerator l.group (κ (s).1) (vS[s]))


local notation "C[" c "]" => {j : Fin 0 // (D).cuspVertex j = c}
local notation "E[" c "]" => {j : Fin r × Fin 2 // (D).edgeVertex j = c}



local notation "yS[" s "]" => (if finTwoEquiv (s).2 then (wS[s])⁻¹ else (wS[s]))

local notation "Word" => Deck R.val
local notation "cS[" s "]" => (D).edgeVertex s
local notation "K[" j "]" => ({κ j} : Finset (Classes.Primitive l.group))
local notation "U[" j "," c "]" => cutComponent l.group (K[j]) (z[c])
local notation "dS[" s "]" => l.equivalence (vS[s])
local notation "base[" i "]" => (WP.V5.Local.CutTree.nativeReferencePSLAxis R.val l (κ i)).deck

variable (f : Deck R.val → Deck R.val → ℝ)
  (hbar : ∀ a b c, barBoundary f a b c = 0)
  (j k : Fin r)
  (Z W : Set ℍ → Deck R.val → ℝ)
  (hZ : ∀ z ∈ cutOpen l.group {κ j}, Regional f (cutComponent l.group {κ j} z) Z)
  (hW : ∀ z ∈ cutOpen l.group {κ k}, Regional f (cutComponent l.group {κ k} z) W)

local notation "A[" j "," s "]" => (U[j,cS[s]])
local notation "bS[" s "]" => if finTwoEquiv (s).2 then (base[(s).1])⁻¹ else (base[(s).1])
local notation "cost[" Z "," j "," i "]" =>
  pairValue f Z (A[j,(i, 0)]) (A[j,(i, 1)]) (dS[(i, 0)]) (dS[(i, 1)]) (base[i])

theorem halfword (s : Fin r × Fin 2) :
    (yS[s]) = (dS[s]) * (bS[s]) * (dS[s])⁻¹ := by
  have he : wS[s] = (dS[s]) * (base[s.1]) * (dS[s])⁻¹ := by
    rw [cutLiftGenerator,map_mul,map_mul,map_inv]
    rfl
  rw [he]
  split
  · group
  rfl

set_option maxHeartbeats 1200000 in
-- Compare values before summing the two incidences at each edge.
include hZ hW in
theorem same_cost :
    ∑ i, (cost[Z,j,i]) = ∑ i, (cost[W,k,i]) := by
  have h := halfwall_sum (D).edgeVertex
    (fun c s => Z (U[j,c]) ((dS[s]) * (bS[s]) * (dS[s])⁻¹))
    (fun c s => W (U[k,c]) ((dS[s]) * (bS[s]) * (dS[s])⁻¹))
    (fun s => shiftTerm f (dS[s]) (bS[s]))
    (fun i => f (base[i]) (base[i])⁻¹ + f 1 1)
    (by
      intro c
      simp only [← halfword R l κ hi hs hd hf P₀]
      exact compare_region R l κ hi hs hd hf P₀ f j k Z W hZ hW c)
  exact h

include hZ hbar in
theorem cost_in_frame (i : Fin r) (u : Word) :
    cost[Z,j,i] = Z ((u * (dS[(i, 0)])⁻¹) • (A[j,(i, 0)])) (u * (base[i]) * u⁻¹) -
      Z ((u * (dS[(i, 1)])⁻¹) • (A[j,(i, 1)])) (u * (base[i]) * u⁻¹) := by
  have hr (s : Fin r × Fin 2) : Regional f (A[j,s]) Z :=
    hZ _ (cutOpen_antitone l.group (edge_mono R l κ hi j)
      (GlobalFactory.lift_mem l.group F (v[cS[s]])))
  have he (s : Fin r × Fin 2) := wall_fixes R l κ hi hs hd hf P₀ j s
  have he' (s : Fin r × Fin 2) :
      ((dS[s]) * (bS[s]) * (dS[s])⁻¹) • (A[j,s]) = (A[j,s]) := by
    rw [← halfword R l κ hi hs hd hf P₀]
    exact he s
  exact pair_in_frame f hbar Z _ _ _ u (hr (i,0)) (hr (i,1)) (he' (i,0)) (he' (i,1))

include hZ hbar in
theorem cost_zero (i : Fin r) (hne : i ≠ j) : cost[Z,j,i] = 0 := by
  have he (e : Fin 2) :
      (dS[(i, e)])⁻¹ • (A[j,(i, e)]) =
        cutComponent l.group (K[j]) ((Classes.representative l.group (κ i)).axis 0) :=
    uncut_region R l F (κ i) (κ j) (orderedCutEquiv l.group κ hi j).property
      (hd i j hne) _ _ (GlobalFactory.lift_mem l.group F (v[cS[(i, e)]]))
      (OppositeRegluing.sideLine_frontier l.group κ hi hs hd hf β i e)
  rw [cost_in_frame R l κ hi hs hd hf P₀ f hbar j Z hZ i 1]
  simp only [one_mul,he,sub_self]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
