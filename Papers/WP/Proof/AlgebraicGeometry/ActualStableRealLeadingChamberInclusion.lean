import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingChildMarking

/-! Read off the core marking and all its peripheral words in the ambient group. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (P : PeripheralSystem R.val n) (Aut : GeometricMarkingGroup P)
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤) (i₀ : Fin r)

local notation "Γ" => R.val
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "hsimple" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "Q" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F
  ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "G" c:max => cutSurface Γ l F (z c)
local notation "m" c:max => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "I" c:max => originalNativeRegluingStabilizer R l P κ hi hs hd hf c
local notation "V" c:max => originalNativeRegluingChamber R l P κ hi hs hd hf c
local notation "Ω" c:max => FiniteCut.pieceGroup l.group F (z c)
local notation "hSub" c:max => original_finite_cut_deck_inclusion R l F (z c) (G c) (m c) rfl
local notation "ce" c:max => (Fintype.equivFin {j : Fin n // (Q).cuspVertex j = c}).symm
local notation "be" c:max => (Fintype.equivFin {i : Fin r × Fin 2 // (Q).edgeVertex i = c}).symm
local notation "PC" c:max => orderedNativeMixedCusps R l κ hi hs hd hf β c (ce c)
local notation "PB" c:max => orderedNativeMixedBoundary R l κ hi hs hd hf β c (be c)
local notation "T" => referenceOrderedOrientedStabilizer Aut a


local notation "childToNative" M:max c:max => (M c).equivalence.trans (m c).equivalence.symm
local notation "J" M:max c:max => (childToNative M c).trans (I c)
local notation "embed" M:max c:max => markedChamberDeckEmbedding (M c) (hSub c)

theorem child_embedding (Z : Fin (Q).components → Fixed)
    (idx : ∀ c, Fin ((Q).boundaryCount c) ≃ Fin (Z c).n)
    (M : ∀ c, ChildMarking R l κ hi hs hd hf P c (Z c) (idx c))
     (c : Fin (Q).components) (b : Deck (Z c).Source.val) :
      ((J M c) b).val = (embed M c) b :=
    original_native_regluing_stabilizer_eq_complete_child_inclusion R l P κ hi hs hd hf c
      ((M c).equivalence b)

theorem child_cuffs (Z : Fin (Q).components → Fixed)
    (idx : ∀ c, Fin ((Q).boundaryCount c) ≃ Fin (Z c).n)
    (M : ∀ c, ChildMarking R l κ hi hs hd hf P c (Z c) (idx c))
     (c : Fin (Q).components) (i : Fin ((Z c).n)) :
      (∃ j : Fin n, pslConjugateOrInverse (P.generator j) ((J M c) ((Z c).P.generator i)).val) ∨
        ∃ j : Fin r, pslConjugateOrInverse (a j).deck ((J M c) ((Z c).P.generator i)).val := by
  let q : (Q).Boundary c ≃ Fin ((Z c).n) :=
    (Fintype.equivFin ((Q).Boundary c)).trans (idx c)
  obtain ⟨b,rfl⟩ := q.surjective i
  rw [child_embedding R l P κ hi hs hd hf Z idx M]
  rcases b with b | b
  · exact Or.inl ⟨b.val,original_reference_marked_chamber_cusp_word_reindex R l κ hi hs hd hf P
      c (idx c) (Z c).P (M c) b⟩
  · exact Or.inr ⟨b.val.1,
      original_reference_marked_chamber_boundary_word_reindex R l κ hi hs hd hf P
      c (idx c) (Z c).P (M c) b⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
