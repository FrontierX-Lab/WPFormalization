import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShorePhysical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreSides

/-! Assemble both native sides and count the original ends. -/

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

open scoped Pointwise
namespace Shore

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n : ℕ}
  (κ : Fin 1 → Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (P₀ : PeripheralSystem R.val n)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
set_option quotPrecheck false
local notation "v[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group F (v[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion R l F (z[c]) (Γ[c]) (m[c]) rfl



include hi hs hd

set_option maxHeartbeats 900000 in
-- The cut descriptor distinguishes the two translated sides without a choice of orientation.
theorem both_physical (a : PSLAxis R.val) (S : CutSides a)
    (hc : Classes.trace l.group (κ 0) = OrbitSurface.projection l.group '' range a.axis)
    (u : l.group) (hWall : axisLift l.group (κ 0) u = axisWall a)
    (hu : l.equivalence (cutLiftGenerator l.group (κ 0) u) = a.deck ∨
      l.equivalence (cutLiftGenerator l.group (κ 0) u) = a.deck⁻¹)
    (hG : CompleteFiniteType.geometricGenus l.group hf = 0) :
    IsSeparatingCut S ∧ ∃ i j : ℕ, i - 1 + (j - 1) = n ∧
      Nonempty (SingleChamber P₀ a S.left i) ∧ Nonempty (SingleChamber P₀ a S.right j) := by
  have hEuler := cut_euler l.group κ hi hs hd hf β
  change (∑ i : Fin (D).components, (D).genus i) + 1 + 1 =
    CompleteFiniteType.geometricGenus l.group hf + (D).components at hEuler
  rw [hG] at hEuler
  obtain ⟨e,he,hgen,hhalf,hmin,hsum⟩ := singleton_descriptor (D)
    (cut_connected l.group κ hi hs hd hf β) hEuler
    (native_marked_vertex_stable l.group κ hi hs hd hf β)
  have ht (i : Fin 2) : (D).boundaryCount (e i) =
      Fintype.card {j : Fin n // (D).cuspVertex j = e i} + 1 := by
    change Fintype.card ({d : Fin n // (D).cuspVertex d = e i} ⊕
      {d : Fin 1 × Fin 2 // (D).edgeVertex d = e i}) = _
    rw [Fintype.card_sum,hhalf i]
  have hSides (i : Fin 2) :
      ∃ C : CutComponent a, (C = S.left ∨ C = S.right) ∧
        (∃ d : Deck R.val, componentRegion a C = d • cutComponent l.group F (z[e i])) ∧
        Nonempty (SingleChamber P₀ a C ((D).boundaryCount (e i))) := by
    rw [he]
    apply physical_side R l κ hi hs hd hf P₀ a S hc u hWall hu i
    · rw [← he]
      exact hhalf i
    · exact hgen _
    rw [← he,ht i]
    exact Nat.succ_le_succ (hmin i)
  refine both_sides P₀ a S _ _ _ _ ?_ ?_ (hSides 0) (hSides 1)
  · exact not_translated R.val l F (v[e 0]) (v[e 1])
      ((componentEquiv l.group κ hi hs hd hf β).symm.injective.ne
      (e.injective.ne (by decide : (0 : Fin 2) ≠ 1)))
  rw [ht,ht,Nat.add_sub_cancel,Nat.add_sub_cancel]
  exact hsum

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
