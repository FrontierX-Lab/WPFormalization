import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedCutSeamPairings

/-! The same genuine native refined edge is a loop exactly when its
two distinct actual upstairs shores have the same downstairs chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing WP.Geometry.HyperbolicCusps

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "D" => cutData l.group κ hi hs hd hf β
local notation "cut" => (nativeReferencePSLAxis Γ.val l ∘ κ)
local notation "C" => originalRefinedCutRepresentative Γ l κ hi hs hd hf β
local notation "a[" e ";" j "]" => (D).edgeVertex (e,j)
local notation "b[" e ";" j "]" => l.equivalence (sideDeck l.group κ hi hs hd hf β e j)
local notation "W[" e ";" g "]" => originalLiftedWall Γ.val cut e g
local notation "U[" c "]" => componentRegion Γ.val cut c
local notation "Dwn" => downstairsComponent Γ.val cut

/-- Compare the actual selected original edge with any of its based
lifts. The two native labels coincide exactly for a true loop. -/
theorem original_refined_selected_side_is_loop_iff
    (i : Fin r) (d : Deck Γ.val) (u v : Vertex Γ.val cut) (hne : u ≠ v)
    (hU : (W[i;d]).val ⊆ frontier U[u]) (hV : (W[i;d]).val ⊆ frontier U[v]) :
    a[i;0] = a[i;1] ↔ ∃ g : Deck Γ.val, g • u = v := by
  have hS := nativeReferencePSLAxes_simple Γ.val l κ hs hd
  let step := b[i;1] * b[i;0]⁻¹
  let k := d * b[i;1]⁻¹
  let u₀ := step • C a[i;0]
  let v₀ := C a[i;1]
  obtain ⟨hn,h₀,h₁⟩ := original_refined_signed_seam_pairing Γ l κ hi hs hd hf β i
  have hW : moveWall Γ.val cut k W[i;b[i;1]] = W[i;d] := by
    apply Subtype.ext
    change (fun z : ℍ => (k : PSL2) • z) '' ((fun z : ℍ => (b[i;1] : PSL2) • z) '' range (cut i).axis) = _
    rw [image_image]
    apply image_congr
    intro z _
    rw [←mul_smul,show (k : PSL2) * (b[i;1] : PSL2) = (d : PSL2) by simp [k]]
  have h₀' := moveWall_frontier Γ.val cut k W[i;b[i;1]] h₀
  have h₁' := moveWall_frontier Γ.val cut k W[i;b[i;1]] h₁
  rw [hW] at h₀' h₁'
  have hn' : k • u₀ ≠ k • v₀ := fun he => hn ((componentAction Γ.val cut k).injective he)
  have hPair := same_wall_neighbor_pairs Γ.val cut hS W[i;d] hne hn' hU hV h₀' h₁'
  have hMove (g : Deck Γ.val) (z : Vertex Γ.val cut) : Dwn (g • z) = Dwn z :=
    ((CutTree.Classical.downstairs_component_orbit Γ.val cut hS z (g • z)).mpr ⟨g,rfl⟩).symm
  have hEq : Dwn u = Dwn v ↔ Dwn (C a[i;0]) = Dwn (C a[i;1]) := by
    rcases hPair with ⟨hU,hV⟩ | ⟨hU,hV⟩
    · change u = k • u₀ at hU
      change v = k • v₀ at hV
      rw [hU,hV,hMove k u₀,hMove k v₀]
      change Dwn (step • C a[i;0]) = Dwn (C a[i;1]) ↔ _
      rw [hMove]
    · change u = k • v₀ at hU
      change v = k • u₀ at hV
      rw [hU,hV,hMove k v₀,hMove k u₀]
      change Dwn (C a[i;1]) = Dwn (step • C a[i;0]) ↔ _
      rw [hMove,eq_comm]
  exact (original_refined_cut_chamber_labels Γ l κ hi hs hd hf β).eq_iff.symm.trans
    (hEq.symm.trans (CutTree.Classical.downstairs_component_orbit Γ.val cut hS u v))

#print axioms original_refined_selected_side_is_loop_iff

end WP.V5.BoundaryRelabelProposal
