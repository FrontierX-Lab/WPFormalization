import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreSlot

/-! Realize all labels and the mixed representation of the native one-waist chamber. -/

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

namespace Shore

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Function.Injective κ)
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

set_option maxHeartbeats 900000 in
-- Deck projections are transported through the native lift and the prescribed marking.
theorem native_one_waist (s : Fin r × Fin 2)
    (h₁ : Fintype.card {j // (D).edgeVertex j = (D).edgeVertex s} = 1)
    (hg : (D).genus ((D).edgeVertex s) = 0)
    (hk : 3 ≤ (D).boundaryCount ((D).edgeVertex s)) :
    let c := (D).edgeVertex s
    let d := l.equivalence (OppositeRegluing.sideDeck l.group κ hi hs hd hf β s.1 s.2)
    let w := (WP.V5.Local.CutTree.nativeReferencePSLAxis R.val l (κ s.1)).deck
    Nonempty (NativeSide P₀ (Γ[c]) (hSub[c]) (d * w * d⁻¹) ((D).boundaryCount c)) := by
  intro c d w
  have h₀ : 2 < 2 * (D).genus c + (D).boundaryCount c := by
    rw [hg, Nat.mul_zero, Nat.zero_add]
    exact hk
  let T := actualWPReference _ _ h₀
  let Q := actualWPPeripheral _ _ h₀
  let A := actualWPPants _ _ h₀
  obtain ⟨M,ρ,hρ,_⟩ :=
    original_refined_cut_has_prescribed_marked_piece_of_reference R l κ hi hs hd hf β c T Q A
  let x := fun i => Classes.length l.group (κ i)
  obtain ⟨hj,ht⟩ := sole_slot (D) s h₁ x (fun i => Classes.length_pos _ _)
  let j := Fintype.equivFin ((D).Boundary c) (Sum.inr ⟨s,rfl⟩)
  refine ⟨⟨hk,T,Q,actualWPPeripheral_positive _ _ h₀,_,ρ,M.equivalence,?_,
    j,hj,fun i hi => (ht i hi).1,?_,?_⟩⟩
  · intro a
    rw [hρ]
    rfl
  · obtain ⟨p,hp,he⟩ := original_reference_stock_cusp_to_halfwall R l κ hi hs hd hf β s
      Q (Equiv.refl _) M
    exact ⟨p,hp,Subtype.ext he⟩
  intro i hi'
  obtain ⟨u,hu⟩ := (ht i hi').2
  rw [hu]
  exact ⟨u.val,original_reference_marked_chamber_cusp_word R l κ hi hs hd hf P₀ c Q M u⟩

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
