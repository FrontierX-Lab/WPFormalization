import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativePeripheralVertex
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeComponentsBetween
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualNestedComponentEquiv

/-! A stock cusp is read at the actual fine chamber stabilized by its
labelled parabolic or retained axial word in the complete child. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Stage1.DisjointCarriers
open WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

private theorem original_fixed_component_signed_translate (S : SurfaceGroup) {q : ℕ}
    (b : Fin q → PSLAxis S) (hb : IsSimpleCut S b) (u : Vertex S b)
    (d e : Deck S) (h : pslConjugateOrInverse d e) (hd : componentAction S b d u = u) :
    ∃ v : Vertex S b, downstairsComponent S b u = downstairsComponent S b v ∧
      componentAction S b e v = v := by
  change d • u = u at hd
  obtain ⟨t,ht | ht⟩ := h
  · refine ⟨t • u,(Classical.downstairs_component_orbit S b hb u (t • u)).mpr ⟨t,rfl⟩,?_⟩
    change e • (t • u) = t • u
    rw [ht,mul_smul,mul_smul,inv_smul_smul,hd]
  · have hd' : d⁻¹ • u = u := by rw [←hd,inv_smul_smul,hd]
    refine ⟨t • u,(Classical.downstairs_component_orbit S b hb u (t • u)).mpr ⟨t,rfl⟩,?_⟩
    change e • (t • u) = t • u
    rw [ht,mul_smul,mul_smul,inv_smul_smul,hd']

variable (R : CofiniteSurfaceGroup) (S : SurfaceGroup) {q : ℕ}
  (a : Fin q → PSLAxis R.val) (b : Fin q → PSLAxis S)
  (ha : IsSimpleCut R.val a) (hb : IsSimpleCut S b)
  (f : Deck R.val ≃* Deck S) (E : Vertex R.val a ≃ Vertex S b)
  (hE : ∀ (d : Deck R.val) (u : Vertex R.val a), E (componentAction R.val a d u) =
    componentAction S b (f d) (E u))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "N" => originalNativeCutDownstairsVertexEquiv R.val l a
local notation "T" => originalTransportedDownstairsEquiv R.val S a b ha hb f E hE
local notation "F" => orderedCut l.group (prescribedNativeTuple R.val l a)

/-- Moving a stock cusp through the actual chamber marking can replace
the parabolic by a retained axial word while preserving the labelled
downstairs fine component. -/
theorem original_nested_stock_peripheral_fixed_component (p : primitiveParabolics l.group)
    (hp : IsParabolicPSL (l.equivalence p.val : PSL2)) (d : Deck S)
    (hWord : pslConjugateOrInverse (f (l.equivalence p.val)) d) :
    ∃ v : Vertex S b, T (N (cuspVertex l.group F (Quotient.mk (parabolicCuspSetoid l.group) p))) =
      downstairsComponent S b v ∧ componentAction S b d v = v := by
  obtain ⟨u,hu,_⟩ := parabolic_fixes_unique_native_component R.val a ha (l.equivalence p.val) hp
  rw [original_native_cusp_vertex_of_fixed_word R.val l a p u hu,
    originalTransportedDownstairsEquiv_apply R.val S a b ha hb f E hE u]
  have hFix : componentAction S b (f (l.equivalence p.val)) (E u) = E u := by
    rw [←hE,hu]
  exact original_fixed_component_signed_translate S b hb (E u) (f (l.equivalence p.val)) d hWord hFix

section Placement

variable (Γ : SurfaceGroup) {m k s : ℕ} (A : Fin m → PSLAxis Γ) (c : CutTree.Vertex Γ A)
  (B : Fin k → PSLAxis Γ) (R₀ : CofiniteSurfaceGroup)

local notation "V" => componentSurface Γ A c
local notation "C" => CutTree.componentRegion Γ A c

/-- The specified stock cusp lands in an actual relative chamber and in
the matching ambient fine chamber, preserving its original fixed word. -/
theorem original_nested_stock_peripheral_placement
    (a₀ : Fin s → PSLAxis R₀.val) (b₀ : Fin s → PSLAxis (componentSurface Γ A c))
    (ha₀ : IsSimpleCut R₀.val a₀) (hb₀ : IsSimpleCut V b₀)
    (f₀ : Deck R₀.val ≃* Deck V) (E₀ : CutTree.Vertex R₀.val a₀ ≃ CutTree.Vertex V b₀)
    (hE₀ : ∀ (d : Deck R₀.val) (u : CutTree.Vertex R₀.val a₀),
      E₀ (componentAction R₀.val a₀ d u) = componentAction V b₀ (f₀ d) (E₀ u))
    (l₀ : SL2Lift (Deck R₀.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    (hCoarse : CutTree.cutOpen Γ B ⊆ CutTree.cutOpen Γ A)
    (hCut : ∀ (z : ℍ) (_ : z ∈ CutTree.componentRegion Γ A c),
      z ∈ CutTree.cutOpen Γ B ↔ z ∈ CutTree.cutOpen (componentSurface Γ A c) b₀)
    (hMeet : ∀ u : CutTree.Vertex V b₀, (C ∩ CutTree.componentRegion V b₀ u).Nonempty)
    (p : primitiveParabolics l₀.group) (hp : IsParabolicPSL (l₀.equivalence p.val : PSL2))
    (d : Deck V) (hWord : pslConjugateOrInverse (f₀ (l₀.equivalence p.val)) d) :
    let N₀ := originalNativeCutDownstairsVertexEquiv R₀.val l₀ a₀
    let T₀ := originalTransportedDownstairsEquiv R₀.val V a₀ b₀ ha₀ hb₀ f₀ E₀ hE₀
    let F₀ := orderedCut l₀.group (prescribedNativeTuple R₀.val l₀ a₀)
    ∃ (u : CutTree.Vertex V b₀) (w : CutTree.Vertex Γ B),
      T₀ (N₀ (cuspVertex l₀.group F₀ (Quotient.mk (parabolicCuspSetoid l₀.group) p))) =
        downstairsComponent V b₀ u ∧ componentAction V b₀ d u = u ∧
      CutTree.componentRegion Γ B w = C ∩ CutTree.componentRegion V b₀ u ∧
      Deck (componentSurface Γ B w) = Deck (componentSurface V b₀ u) := by
  obtain ⟨u,hU,hFix⟩ := original_nested_stock_peripheral_fixed_component R₀ V a₀ b₀ ha₀ hb₀ f₀ E₀ hE₀ l₀ p hp d hWord
  obtain ⟨z,hz,hz'⟩ := hMeet u
  obtain ⟨w,hW,hDeck⟩ := original_nested_cut_component_of_open_iff Γ A c B b₀ hCoarse hCut u z hz hz'
  exact ⟨u,w,hU,hFix,hW,hDeck⟩

end Placement

end WP.V5.GenuineChildCut
