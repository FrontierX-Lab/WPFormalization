import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreMarked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreOriented
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreLabel

/-! Read the oriented half-cuff in the actual group of its component. -/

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


local notation "vS[" s "]" => OppositeRegluing.sideDeck l.group κ hi hs hd hf β (s).1 (s).2
local notation "wS[" s "]" => l.equivalence (cutLiftGenerator l.group (κ (s).1) (vS[s]))

set_option maxHeartbeats 750000 in
-- The labelled frame identifies the direction of the stock generator at the retained wall.
theorem oriented_wall {T : CofiniteSurfaceGroup} {k : ℕ} {L : Fin k → ℝ}
    (Q : PeripheralSystem T.val k) (ρ : BorderedWP.MarkedRepresentation Q L)
    (s : Fin r × Fin 2)
    (f : Deck T.val ≃* Deck (Γ[(D).edgeVertex s])) (hρ : ∀ w, ρ.val.hom w = (f w : PSL2))
    (j : Fin k) (hj : PositiveParabolicPSL (Q.generator j : PSL2))
    (p : Deck (Γ[(D).edgeVertex s])) (hp : pslConjugateOrInverse (f (Q.generator j)) p)
    (he : (p : PSL2) = ((wS[s]) : PSL2)) :
    ∃ x : Deck (Γ[(D).edgeVertex s]), IsConj (f (Q.generator j)) x ∧
      Subgroup.inclusion (hSub[(D).edgeVertex s]) x =
        if finTwoEquiv s.2 then (wS[s])⁻¹ else (wS[s]) := by
  let c := (D).edgeVertex s
  let X := actualCutLiftFrame l.group (κ s.1) (vS[s])
  have hn := native_frame R.val l (κ s.1) (vS[s])
  dsimp only at hn
  rw [← he] at hn
  refine ⟨_,native_oriented Q ρ f hρ j hj p X (Classes.length l.group (κ s.1))
    (Classes.length_pos _ _) (z[c]) (finTwoEquiv s.2) ?_ hn hp,?_⟩
  · intro d
    let a := Subgroup.inclusion (hSub[c]) d
    have ha : a ∈ cutStabilizer R.val l F (z[c]) := by
      obtain ⟨b,hb,hv⟩ := d.property
      exact (show b = a from Subtype.ext hv) ▸ hb
    rw [cut_stabilizer,MulAction.mem_stabilizer_iff] at ha
    have hu : (d : PSL2) • (z[c]) ∈ cutComponent l.group F (z[c]) := by
      rw [← ha]
      exact ⟨_,mem_cutComponent _ _ _ (GlobalFactory.lift_mem _ _ _),rfl⟩
    exact OppositeRegluing.marked_side_actual_frame_sign l.group κ hi hs hd hf β s.1 s.2 _ hu
  · have he' : Subgroup.inclusion (hSub[c]) p = (wS[s]) := Subtype.ext he
    split
    · exact congrArg Inv.inv he'
    · exact he'

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
