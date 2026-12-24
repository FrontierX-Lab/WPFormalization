import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedCost
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedFine

/-! Align the unique remaining contribution with the physical left-to-right jump. -/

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


set_option maxHeartbeats 1700000 in
-- Compare the two physical normalizations at the common oriented lift.
include hZ hbar in
theorem cost_jump (a : PSLAxis R.val) (S : CutSides a)
    (hc : Classes.trace l.group (κ j) = OrbitSurface.projection l.group '' range a.axis)
    (u : l.group) (hWall : axisLift l.group (κ j) u = axisWall a)
    (hu : l.equivalence (cutLiftGenerator l.group (κ j) u) = a.deck ∨
      l.equivalence (cutLiftGenerator l.group (κ j) u) = a.deck⁻¹)
    (hy : ∀ C : CutComponent a, Regional f (componentRegion a C) Z) :
    (∑ i, (cost[Z,j,i])) =
      Z (componentRegion a S.right) a.deck - Z (componentRegion a S.left) a.deck := by
  rw [Finset.sum_eq_single j]
  · let d (i : Fin 2) := l.equivalence (u * (vS[(j, i)])⁻¹)
    let p := l.equivalence (cutLiftGenerator l.group (κ j) u)
    have he (i : Fin 2) : d i * (wS[(j, i)]) * (d i)⁻¹ = p := by
      unfold d p cutLiftGenerator
      simp only [map_mul,map_inv]
      group
    have h₀ : d 0 * (yS[(j, 0)]) * (d 0)⁻¹ = p := he 0
    have h₁ : d 1 * (yS[(j, 1)]) * (d 1)⁻¹ = p⁻¹ := by
      change d 1 * (wS[(j, 1)])⁻¹ * (d 1)⁻¹ = p⁻¹
      rw [← he 1]
      group
    have hreg := fine_signed_region R l κ hi hs hd hf P₀ j a S hc u hWall
    have hGen : l.equivalence u * (base[j]) * (l.equivalence u)⁻¹ = p := by
      unfold p cutLiftGenerator
      rw [map_mul,map_mul,map_inv]
      rfl
    have hd' (i : Fin 2) : l.equivalence u * (dS[(j, i)])⁻¹ = d i := by
      dsimp only [d]
      rw [map_mul,map_inv]
    rw [cost_in_frame R l κ hi hs hd hf P₀ f hbar j Z hZ j (l.equivalence u),hGen,hd',hd']
    rcases hu with h | h
    · have hl := hreg 1 true (h₁.trans (congrArg Inv.inv h))
      have hr := hreg 0 false (h₀.trans h)
      change p = a.deck at h
      rw [← hl,← hr,h]
      rfl
    have hl := hreg 0 true (h₀.trans h)
    have hr := hreg 1 false ((h₁.trans (congrArg Inv.inv h)).trans (inv_inv _))
    change p = a.deck⁻¹ at h
    rw [← hl,← hr,h]
    change Z (componentRegion a S.left) a.deck⁻¹ - Z (componentRegion a S.right) a.deck⁻¹ = _
    have ht := OnRegion.inverse f (hy S.left).1 a.deck (S.edgeLeft (seamWord S).property)
    have ht' := OnRegion.inverse f (hy S.right).1 a.deck (S.edgeRight (seamWord S).property)
    linarith only [ht,ht']
  · exact fun i _ hne => cost_zero R l κ hi hs hd hf P₀ f hbar j Z hZ i hne
  exact fun h => (h (Finset.mem_univ _)).elim

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
