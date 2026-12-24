import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedPrescribedPieces
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedCutSeamPairings
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeCofiniteMixedCutCore
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedRetwistOriginalGenerators
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFlipRealization
import Papers.WP.Proof.Topology.ActualMarkedCutGraphConnected

/-! Every actual original refined cofinite cut is recovered at one
parameter of the continuous prescribed retwist of its own marked pieces. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCusps WP.RandomGeometry.PlanarCut GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W₀ : ClassicalWPSource SB)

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
local notation "b[" e ";" j "]" => l.equivalence (sideDeck l.group κ hi hs hd hf β e j)
local notation "U[" c "]" => componentRegion Γ.val cut c
local notation "W[" e ";" g "]" => originalLiftedWall Γ.val cut e g
local notation "z[" c "]" => GlobalFactory.lift l.group K ((componentEquiv l.group κ hi hs hd hf β).symm c)

/-- The entire same actual deck group and every named waist are the
literal initial slice of one prescribed physical retwist of the refined cut. -/
theorem original_refined_cut_inverse_prescribed_retwist_on_tree
    (root : Fin (D).components)
    (T : SimpleGraph (Fin (D).components)) (hT : T.IsTree) (label : T.edgeSet → Fin r)
    (hLabel : ∀ e, edgePair D (label e) = e.val) :
    let st := native_marked_vertex_stable l.group κ hi hs hd hf β
    let x : PositiveLengths r := ⟨fun i => Classes.length l.group (κ i),fun i => Classes.length_pos l.group (κ i)⟩
    ∃ (ρ : ∀ c, PieceRepresentation W₀ D st x.val c) (s : Fin r → ℝ)
      (q : Fin (D).components → C(Fin r → ℝ,PSL2)),
      let F := actual_prescribed_graph_frames W₀ D st x ρ (fun _ => 0)
      q root = 1 ∧
      (∀ e t, q a[label e;1] t * (F.physicalRetwist t).motion (label e) = q a[label e;0] t) ∧
      (∀ a b, ∃ u : Word (F.continuousRetwistAlgebra q) a b, u.eval = 1) ∧
      Deck Γ.val = generated ((F.physicalRetwist s).nativeAlgebra fun c => q c s) ∧
      (∀ c, q c s ∈ Deck Γ.val) ∧
      (∀ i, ∃ d : Deck Γ.val, (F.physicalRetwist s).placedAxis (fun c => q c s) (i,1) =
        (W[i;d]).val) ∧
      ∀ c, (ρ c).val.hom.range = Deck (componentSurface Γ.val cut (C c)) := by
  let st := native_marked_vertex_stable l.group κ hi hs hd hf β
  let x : PositiveLengths r := ⟨fun i => Classes.length l.group (κ i),fun i => Classes.length_pos l.group (κ i)⟩
  choose M ρ hRep hImage using fun c => original_refined_cut_has_prescribed_marked_piece W₀ Γ l κ hi hs hd hf β c st
  let F := actual_prescribed_graph_frames W₀ D st x ρ (fun _ => 0)
  have hSimple : IsSimpleCut Γ.val cut := nativeReferencePSLAxes_simple Γ.val l κ hs hd
  have hGroup (c : Fin (D).components) : Deck (componentSurface Γ.val cut (C c)) = (ρ c).val.hom.range := by
    rw [←original_refined_cut_chamber_group Γ l κ hi hs hd hf β,←hImage c]
    rfl
  have hCh (c : Fin (D).components) : U[C c] = interior (CoreCover.coreDomain (ρ c).val.hom.range) := by
    change U[C c] = interior (CoreCover.coreDomain (Deck (BorderedWP.markedImage (ρ c))))
    rw [hImage,←native_cofinite_pieceDomain_eq_core Γ l κ hs hd z[c]
      (GlobalFactory.lift_mem l.group K ((componentEquiv l.group κ hi hs hd hf β).symm c)),
      pieceDomain_interior_eq_component,original_refined_cut_chamber_region Γ l κ hi hs hd hf β]
    exact GlobalFactory.lift_mem l.group K _
  have hNamed (p : Fin r × Fin 2) :
      ∃ d : Deck Γ.val, d ∈ componentStabilizer Γ.val cut (C ((D).edgeVertex p)) ∧
        range (conjugateAxis (F.frame p.1 p.2)) = (W[p.1;d*b[p.1;p.2]]).val := by
    let c := (D).edgeVertex p
    obtain ⟨d,hLine⟩ := original_refined_prescribed_halfwall_axis W₀ Γ l κ hi hs hd hf β st p (M c)
    have hD : (d : PSL2) ∈ Deck (componentSurface Γ.val cut (C c)) :=
      (original_refined_cut_chamber_group Γ l κ hi hs hd hf β c) ▸ d.property
    obtain ⟨a,ha,he⟩ := Subgroup.mem_map.mp hD
    refine ⟨a,ha,?_⟩
    rw [←F.axis_exact]
    have hR : prescribedCuffDeck W₀ D st x ρ p.1 p.2 =
        (M c).representation.hom ((pieceReference W₀ D st c).generator (prescribedCuffSlot D p.1 p.2)) := by
      unfold prescribedCuffDeck
      rw [hRep]
    rw [hR,hLine,←original_refined_signed_halfwall_line Γ l κ hi hs hd hf β p.1 p.2]
    change (fun z : ℍ => (d : PSL2) • z) ''
      ((fun z : ℍ => (b[p.1;p.2] : PSL2) • z) '' range (cut p.1).axis) = _
    change (a : PSL2) = (d : PSL2) at he
    rw [←he,image_image]
    exact image_congr fun z _ => (mul_smul (a : PSL2) (b[p.1;p.2] : PSL2) z).symm
  choose a ha hAxis using hNamed
  let j (e : Fin r) (i : Fin 2) := a (e,i) * b[e;i]
  let step (e : Fin r) := j e 1 * (j e 0)⁻¹
  have hWall (e : Fin r) :
      let c₀ := componentAction Γ.val cut (step e) (C a[e;0])
      let c₁ := C a[e;1]
      c₀ ≠ c₁ ∧ (W[e;j e 1]).val ⊆ frontier U[c₀] ∧ (W[e;j e 1]).val ⊆ frontier U[c₁] := by
    let step₀ := b[e;1] * b[e;0]⁻¹
    obtain ⟨hn,hL,hR⟩ := original_refined_signed_seam_pairing Γ l κ hi hs hd hf β e
    have hStep : step e = a (e,1) * step₀ * (a (e,0))⁻¹ := by dsimp only [step,j,step₀]; group
    have h₀ : (a (e,0))⁻¹ • C a[e;0] = C a[e;0] :=
      (componentStabilizer Γ.val cut (C a[e;0])).inv_mem (ha (e,0))
    have h₁ : a (e,1) • C a[e;1] = C a[e;1] := ha (e,1)
    have hAction : componentAction Γ.val cut (step e) (C a[e;0]) =
        a (e,1) • (step₀ • C a[e;0]) := by
      change step e • C a[e;0] = _
      rw [hStep,mul_smul,h₀,mul_smul]
    have hW : moveWall Γ.val cut (a (e,1)) W[e;b[e;1]] = W[e;j e 1] := by
      apply Subtype.ext
      change (fun z : ℍ => (a (e,1) : PSL2) • z) ''
        ((fun z : ℍ => (b[e;1] : PSL2) • z) '' range (cut e).axis) = _
      rw [image_image]
      exact image_congr fun z _ => (mul_smul (a (e,1) : PSL2) (b[e;1] : PSL2) z).symm
    dsimp only
    rw [hAction,←hW,←h₁]
    exact ⟨fun h => hn ((componentAction Γ.val cut (a (e,1))).injective h),
      moveWall_frontier Γ.val cut _ _ hL,moveWall_frontier Γ.val cut _ _ hR⟩
  have hLeft (e : Fin r) :
      (fun z : ℍ => (step e : PSL2) • z) '' range (conjugateAxis (F.frame e 0)) = (W[e;j e 1]).val := by
    rw [hAxis (e,0)]
    change (fun z : ℍ => (step e : PSL2) • z) ''
      ((fun z : ℍ => (j e 0 : PSL2) • z) '' range (cut e).axis) = _
    rw [image_image]
    apply image_congr
    intro z _
    rw [←mul_smul,show (step e : PSL2) * (j e 0 : PSL2) = (j e 1 : PSL2) by simp [step]]
  obtain ⟨s,q,hRoot,hTree,hPaths,hDeck,hLocal,hWallEq⟩ := F.exists_original_inverse_prescribed_retwist_family_on_tree
    Γ.val cut C step (fun e => j e 1) hSimple root T hT label hLabel
    (original_refined_cut_chamber_labels Γ l κ hi hs hd hf β) hCh hGroup hWall hLeft (fun e => hAxis (e,1))
  exact ⟨ρ,s,q,hRoot,hTree,hPaths,hDeck,hLocal,hWallEq,fun c => (hGroup c).symm⟩

#print axioms original_refined_cut_inverse_prescribed_retwist_on_tree

/-- The entire same actual deck group and every named waist are the
literal initial slice of one prescribed physical retwist of the refined cut. -/
theorem original_refined_cut_inverse_prescribed_retwist
    (root : Fin (D).components) :
    let st := native_marked_vertex_stable l.group κ hi hs hd hf β
    let x : PositiveLengths r := ⟨fun i => Classes.length l.group (κ i),fun i => Classes.length_pos l.group (κ i)⟩
    ∃ (ρ : ∀ c, PieceRepresentation W₀ D st x.val c) (s : Fin r → ℝ)
      (q : Fin (D).components → C(Fin r → ℝ,PSL2)),
      let F := actual_prescribed_graph_frames W₀ D st x ρ (fun _ => 0)
      q root = 1 ∧
      (∀ a b, ∃ u : Word (F.continuousRetwistAlgebra q) a b, u.eval = 1) ∧
      Deck Γ.val = generated ((F.physicalRetwist s).nativeAlgebra fun c => q c s) ∧
      (∀ c, q c s ∈ Deck Γ.val) ∧
      (∀ i, ∃ d : Deck Γ.val, (F.physicalRetwist s).placedAxis (fun c => q c s) (i,1) =
        (W[i;d]).val) ∧
      ∀ c, (ρ c).val.hom.range = Deck (componentSurface Γ.val cut (C c)) := by
  obtain ⟨T,_,hT,label,_,hLabel,_,_⟩ := labelled_spanning_tree_placement_of_group D
    (cut_connected l.group κ hi hs hd hf β) root (fun _ => (1 : PSL2))
  obtain ⟨ρ,s,q,hRoot,_,hPaths,hDeck,hLocal,hWallEq,hGroups⟩ :=
    original_refined_cut_inverse_prescribed_retwist_on_tree W₀ Γ l κ hi hs hd hf β root T hT label hLabel
  exact ⟨ρ,s,q,hRoot,hPaths,hDeck,hLocal,hWallEq,hGroups⟩

#print axioms original_refined_cut_inverse_prescribed_retwist

end WP.V5.BoundaryRelabelProposal
