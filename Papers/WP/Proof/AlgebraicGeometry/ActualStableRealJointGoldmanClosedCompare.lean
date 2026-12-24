import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedUncut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedSum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedPhysical

/-! Each refined chamber has the same total for any coarser primitive system. -/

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

theorem full_relation (c : Fin (D).components) :
    ∃ q : E[c] → Deck (Γ[c]), (∏ s, Abelianization.of (q s)) = 1 ∧
      ∀ s, Subgroup.inclusion (hSub[c]) (q s) = (yS[s.val]) := by
  have h₀ : 2 < 2 * (D).genus c + (D).boundaryCount c :=
    native_marked_vertex_stable l.group κ hi hs hd hf β c
  have hB := pants_peripheral_product (actualWPPants _ _ h₀) (actualWPPeripheral_positive _ _ h₀)
  obtain ⟨p,q,h,_,hq⟩ := component_relation R l κ hi hs hd hf P₀
    (fun i => Fin.elim0 i) c h₀ hB
  have h₁ : (∏ s, Abelianization.of (p s)) = 1 :=
    Finset.prod_eq_one fun i _ => Fin.elim0 i.val
  rw [h₁,one_mul] at h
  exact ⟨q,h,hq⟩

include hi in
omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
theorem edge_mono : (K[j]) ⊆ F :=
  Finset.singleton_subset_iff.mpr (orderedCutEquiv l.group κ hi j).property

theorem wall_fixes (s : Fin r × Fin 2) :
    (yS[s]) • (U[j,cS[s]]) = U[j,cS[s]] := by
  let c := (D).edgeVertex s
  obtain ⟨q,_,hq⟩ := full_relation R l κ hi hs hd hf P₀ c
  rw [← show Subgroup.inclusion (hSub[c]) (q ⟨s,rfl⟩) = (yS[s]) from hq _]
  exact restrict_stabilizer R l F (edge_mono R l κ hi j) (z[c])
    (GlobalFactory.lift_mem l.group F (v[c])) _ (deck_region R l F (z[c]) (hSub[c]) _)

set_option maxHeartbeats 1600000 in
-- Compare the two restrictions as primitives on the same physical chamber.
include hZ hW in
theorem compare_region (c : Fin (D).components) :
    (∑ s : E[c], Z (U[j,c]) (yS[s.val])) =
    (∑ s : E[c], W (U[k,c]) (yS[s.val])) := by
  obtain ⟨q,h,hq⟩ := full_relation R l κ hi hs hd hf P₀ c
  let m := Subgroup.inclusion (hSub[c])
  have hz := GlobalFactory.lift_mem l.group F (v[c])
  have h₁ := edge_mono R l κ hi j
  have h₂ := edge_mono R l κ hi k
  let V := cutComponent l.group F (z[c])
  have hm (g : Deck (Γ[c])) : m g • V = V := deck_region R l F (z[c]) (hSub[c]) g
  have hz₁ := hZ _ (cutOpen_antitone l.group h₁ hz)
  have hz₂ := hW _ (cutOpen_antitone l.group h₂ hz)
  have hZ' : OnRegion f V (Z (U[j,c])) := fun a b ha hb => hz₁.1 a b
    (restrict_stabilizer R l F h₁ _ hz a ha) (restrict_stabilizer R l F h₁ _ hz b hb)
  have hW' : OnRegion f V (W (U[k,c])) := fun a b ha hb => hz₂.1 a b
    (restrict_stabilizer R l F h₂ _ hz a ha) (restrict_stabilizer R l F h₂ _ hz b hb)
  have ha := boundary_sum f hZ' hW' m hm q h
  refine Eq.trans ?_ (ha.trans ?_)
  · exact Finset.sum_congr rfl fun s _ => congrArg (Z (U[j,c])) (hq s).symm
  exact Finset.sum_congr rfl fun s _ => congrArg (W (U[k,c])) (hq s)

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
