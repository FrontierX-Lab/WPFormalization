import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualNativeSignedSeamTransitions
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedCutRepresentatives
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCutGraphGeneration

/-! The effective original signed transitions pair the literal
chosen native chambers across every edge of a refined original cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
open WP.Geometry.HyperbolicCusps

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "D" => cutData l.group κ hi hs hd hf β
local notation "K" => orderedCut l.group κ
local notation "cut" => (nativeReferencePSLAxis Γ.val l ∘ κ)
local notation "C" => originalRefinedCutRepresentative Γ l κ hi hs hd hf β
local notation "a[" e ";" j "]" => (D).edgeVertex (e,j)
local notation "z[" c "]" => GlobalFactory.lift l.group K ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "g[" e ";" j "]" => sideDeck l.group κ hi hs hd hf β e j
local notation "b[" e ";" j "]" => l.equivalence g[e;j]
local notation "W[" e ";" g "]" => originalLiftedWall Γ.val cut e g
local notation "U[" c "]" => componentRegion Γ.val cut c

/-- Effective PSL and native SL give the same full chosen signed line. -/
theorem original_refined_signed_halfwall_line (e : Fin r) (j : Fin 2) :
    (W[e;b[e;j]]).val = axisLift l.group (κ e) g[e;j] := by
  change (fun p : ℍ => (b[e;j] : PSL2) • p) '' range (Classes.representative l.group (κ e)).axis =
    (fun p : ℍ => g[e;j] • p) '' range (Classes.representative l.group (κ e)).axis
  exact image_congr fun p _ => lift_action (Deck Γ.val) l g[e;j] p

/-- The actual signed original transition supplies the actual two
distinct incident PSL chambers, allowing a self-pair in the quotient. -/
theorem original_refined_signed_seam_pairing (e : Fin r) :
    let d := b[e;1] * b[e;0]⁻¹
    let a := componentAction Γ.val cut d (C a[e;0])
    let b := C a[e;1]
    a ≠ b ∧
      (W[e;b[e;1]]).val ⊆ frontier U[a] ∧ (W[e;b[e;1]]).val ⊆ frontier U[b] := by
  let d := b[e;1] * b[e;0]⁻¹
  have hLine (j : Fin 2) : (W[e;b[e;j]]).val ⊆ frontier U[C a[e;j]] := by
    rw [original_refined_signed_halfwall_line]
    have h := sideLine_frontier l.group κ hi hs hd hf β e j
    change axisLift l.group (κ e) g[e;j] ⊆ frontier (pieceDomain l.group K z[a[e;j]]) at h
    have hz := GlobalFactory.lift_mem l.group K ((componentEquiv l.group κ hi hs hd hf β).symm a[e;j])
    rw [frontier, (pieceDomain_closed l.group K z[a[e;j]]).closure_eq,
      pieceDomain_interior_eq_component _ _ _ hz,pieceDomain,original_refined_cut_chamber_region Γ l κ hi hs hd hf β] at h
    rw [frontier,(componentRegion_isOpen Γ.val cut _).interior_eq]
    exact h
  have hMoved : moveWall Γ.val cut d W[e;b[e;0]] = W[e;b[e;1]] := by
    apply Subtype.ext
    change (fun p : ℍ => (d : PSL2) • p) '' ((fun p : ℍ => (b[e;0] : PSL2) • p) '' range (cut e).axis) = _
    rw [image_image]
    apply image_congr
    intro p _
    rw [←mul_smul,show (d : PSL2) * (b[e;0] : PSL2) = (b[e;1] : PSL2) by simp [d]]
  have hDis := (original_native_signed_halfwall_transition l.group κ hi hs hd hf β e).2
  have hAction : (fun p : ℍ => (g[e;1] * g[e;0]⁻¹) • p) = fun p : ℍ => (d : PSL2) • p := by
    funext p
    change ((g[e;1] * g[e;0]⁻¹ : l.group) : SL(2,ℝ)) • p = _
    have h := (lift_action (Deck Γ.val) l (g[e;1] * g[e;0]⁻¹) p).symm
    simpa only [map_mul,map_inv,d] using h
  have hDist : componentAction Γ.val cut d (C a[e;0]) ≠ C a[e;1] := by
    intro h
    change Disjoint ((fun p : ℍ => (g[e;1] * g[e;0]⁻¹) • p) '' cutComponent l.group K z[a[e;0]])
      (cutComponent l.group K z[a[e;1]]) at hDis
    rw [hAction,original_refined_cut_chamber_region Γ l κ hi hs hd hf β,
      original_refined_cut_chamber_region Γ l κ hi hs hd hf β,←componentRegion_move,h] at hDis
    exact (componentRegion_nonempty Γ.val cut _).ne_empty (disjoint_self.mp hDis)
  have hFront := moveWall_frontier Γ.val cut d W[e;b[e;0]] (hLine 0)
  rw [hMoved] at hFront
  exact ⟨hDist,hFront,hLine 1⟩

#print axioms original_refined_signed_halfwall_line
#print axioms original_refined_signed_seam_pairing

end WP.V5.BoundaryRelabelProposal
