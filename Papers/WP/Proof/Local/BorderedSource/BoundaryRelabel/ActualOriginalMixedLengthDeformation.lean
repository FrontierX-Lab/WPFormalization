import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedReferenceInitialSewing
import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceOriginalNativeAnchor
import Papers.WP.Proof.Local.DisjointCarriers.ActualStableReferencePants
import Papers.WP.Proof.Local.DisjointCarriers.ContinuousReferencePantsPiecesThrough
import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceMixedLengthsBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFlipRealization
import Papers.WP.Proof.Topology.ActualMarkedCutGraphConnected

/-! Continuous internal length deformations can start on the given actual
mixed marked surface and keep its original exterior boundary lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CutTree WP.V5.GenuineChildCut WP.V5.Stage1.DisjointCarriers
open WP.V5.Local.CutNielsen WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut

private theorem continuous_boundary_readout {n r : ℕ} (D : MulticurveCutData n r)
    (v : Fin D.components) :
    Continuous (fun x : PositiveLengths r => D.boundaryLengths x.val v) := by
  apply continuous_pi
  intro i
  unfold MulticurveCutData.boundaryLengths
  cases (Fintype.equivFin (D.Boundary v)).symm i with
  | inl c => exact continuous_const
  | inr e => exact (continuous_apply e.val.1).comp continuous_subtype_val

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n r : ℕ} (Q : PeripheralSystem Γ.val n) (a : Fin r → PSLAxis Γ.val)
  (hs : IsSimpleCut Γ.val a)

local notation "κ" => prescribedNativeTuple Γ.val l a
local notation "H" => prescribedNativeTuple_simple_disjoint Γ.val l a hs
local notation "hf" => actual_reference_native_finite_area Γ l
local notation "β" => peripheralCuspClassEquiv Γ.val l Q
local notation "G" => cutData l.group (κ) (H).1 (H).2.1 (H).2.2 hf β

set_option maxHeartbeats 3000000 in
-- Transport the exact based graph through the dependent starting lengths.
/-- On the exact original retained chamber, vary the lengths of trinion
cuffs through their given values and leave every exterior piece fixed.
All input measuring words belong to the original mixed marking. -/
theorem exists_original_mixed_length_deformation_through
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (s : X) (x : X → PositiveLengths r)
    (hx : Continuous x) (hBase : ∀ i, (x s).val i = (a i).period)
    (hShape : ∀ v : Fin (G).components,
      ((G).genus v = 0 ∧ (G).boundaryCount v = 3) ∨
        ∀ t, (G).boundaryLengths (x t).val v = (G).boundaryLengths (x s).val v)
    {k m n₀ : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n₀}
    {L : Fin n₀ → ℝ}
    (ι : Fin k → Fin r) (hι : Injective ι)
    (hFixed : ∀ t j, (x t).val (ι j) = (x s).val (ι j))
    (c : Vertex Γ.val (a ∘ ι)) (ρ₀ : BorderedWP.MarkedRepresentation P L)
    (hGroup : ρ₀.val.hom.range = Deck (componentSurface Γ.val (a ∘ ι) c))
    (internal : Fin m → Fin r) (cuffs : Fin m → Deck R.val)
    (hCuff : ∀ i, ((a (internal i)).deck : PSL2) = ρ₀.val.hom (cuffs i)) :
    (∀ t : X, ∃ f : BorderedWP.MarkedRepresentation P L,
      ∀ i, physicalLength (f.val.hom (cuffs i)) = (x t).val (internal i)) ∧
    (∃ (V : Set X) (hs : s ∈ V), IsOpen V ∧
      ∃ f : V → BorderedWP.MarkedRepresentation P L,
        Continuous (fun t => BorderedWP.toMarkedClass (f t)) ∧ (f ⟨s, hs⟩).val = ρ₀.val ∧
        ∀ t i, physicalLength ((f t).val.hom (cuffs i)) = (x t.val).val (internal i)) := by
  have hConn := cut_connected l.group (κ) (H).1 (H).2.1 (H).2.2 hf β
  obtain ⟨root, _⟩ := hConn.1
  obtain ⟨T, _, hT, label, _, hLabel, _, _⟩ :=
    labelled_spanning_tree_placement_of_group (G) hConn root (fun _ => (1 : PSL2))
  choose A B stock using fun v =>
    exists_actual_reference_pants_with_cuff_lengths ((G).genus v) ((G).boundaryCount v)
      (native_marked_vertex_stable l.group (κ) (H).1 (H).2.1 (H).2.2 hf β v)
      ⟨fun _ => 1, fun _ => one_pos⟩ (fun _ => 0)
  let U (v : Fin (G).components) : ReferencePants (A v) (B v) ((G).genus v) :=
    Classical.choose (stock v)
  have hX : (⟨fun i => Classes.length l.group (κ i),
      fun i => Classes.length_pos l.group (κ i)⟩ : PositiveLengths r) = x s :=
    Subtype.ext (funext fun i => (prescribedNativeTuple_length Γ.val l a i).trans (hBase i).symm)
  have hOrigin := exists_actual_refined_reference_initial_sewing_on_tree
    Γ l (κ) (H).1 (H).2.1 (H).2.2 hf β A B U root T hT label hLabel
  rw [hX] at hOrigin
  obtain ⟨σ, phase, F, q, hRoot, hTree, hPaths, hPrim, hMotion, hDeck, hLift, _⟩ := hOrigin
  let u (v : Fin (G).components) : PSL2 := q v
  obtain ⟨b, P₀, hSimple, hCut, hP₀, hWords⟩ :=
    F.original_graph_anchor_from_ordered_native_cut u Γ.val l a hDeck hPaths root hs hLift
  obtain ⟨E, _, _, hE⟩ := original_cut_chambers_of_equal_traces Γ.val (a ∘ ι) (b ∘ ι)
    (fun j => (hCut (ι j)).2.1.symm)
  have hRetained : ρ₀.val.hom.range = Deck (componentSurface Γ.val (b ∘ ι) (E c)) :=
    hGroup.trans (hE c).symm
  obtain ⟨ρ, hρ, hAt⟩ := exists_actual_continuous_reference_pieces_through_with_fixed_vertices
    (G) B U s (fun v t => (G).boundaryLengths (x t).val v)
    (fun v => (continuous_boundary_readout (G) v).comp hx)
    (fun v t => (G).boundaryLengths_nonneg (x t).val (fun j => (x t).property j |>.le) v)
    hShape σ
  have hσ : ρ s = σ := funext hAt
  subst σ
  have hRoot' := congrArg (fun d : Deck Γ.val => (d : PSL2)) hRoot
  refine ⟨fun t => ?_, ?_⟩
  · exact exists_actual_reference_mixed_marked_lengths_between U hρ continuous_const
      s t F hPrim T hT label hLabel root u hRoot' hTree Γ b P₀
      hDeck hSimple (fun i => (hCut i).1) hP₀ ι hι (hFixed t) (E c) ρ₀ hRetained internal cuffs
      (fun i => hCuff i ▸ hWords (internal i))
  · exact exists_open_actual_reference_mixed_length_section_through U hρ continuous_const
      s F hPrim hMotion T hT label hLabel root u hRoot' hTree Γ b P₀
      hDeck hSimple (fun i => (hCut i).1) hP₀ ι hι hFixed (E c) ρ₀ hRetained internal cuffs
      (fun i => hCuff i ▸ hWords (internal i))

end WP.V5.BoundaryRelabelProposal
