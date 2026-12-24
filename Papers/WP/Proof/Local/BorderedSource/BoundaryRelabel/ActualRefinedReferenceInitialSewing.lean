import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedPrescribedPieces
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedCutSeamPairings
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeCofiniteMixedCutCore
import Papers.WP.Proof.Local.DisjointCarriers.ReferenceSewnOriginalDeck
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphWordConnection

/-! Recover the original cofinite matrix group and the named waist lifts
from the marked pieces of its own cut and its actual physical phases. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCusps
open WP.RandomGeometry.PlanarCut GraphSeam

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
local notation "z[" c "]" =>
  GlobalFactory.lift l.group K ((componentEquiv l.group κ hi hs hd hf β).symm c)

set_option maxHeartbeats 3000000 in
-- Compare the literal original adjacent wall actions and their labelled representatives.
/-- On a supplied cofinite cut the marked pieces can be sewn in their own
coordinates. The exact seam phases recover the original deck group and
every named lifted cutting geodesic. -/
theorem exists_actual_refined_reference_initial_sewing_on_tree
    (R : Fin (D).components → CofiniteSurfaceGroup)
    (P : ∀ c, PeripheralSystem (R c).val ((D).boundaryCount c))
    (S : ∀ c, ReferencePants (R c) (P c) ((D).genus c)) (root : Fin (D).components)
    (T : SimpleGraph (Fin (D).components)) (hT : T.IsTree) (label : T.edgeSet → Fin r)
    (hLabel : ∀ e, edgePair D (label e) = e.val) :
    let x : PositiveLengths r := ⟨fun i => Classes.length l.group (κ i),
      fun i => Classes.length_pos l.group (κ i)⟩
    ∃ (ρ : ∀ c, BorderedWP.MarkedRepresentation (P c) ((D).boundaryLengths x.val c))
      (phase : Fin r → ℝ) (F : ReferencePantsGraphFrames D x P ρ phase)
      (q : Fin (D).components → Deck Γ.val),
      q root = 1 ∧
      (∀ e, (q a[label e;1] : PSL2) * F.motion (label e) = (q a[label e;0] : PSL2)) ∧
      (∀ a b, ∃ w : Word (F.nativeAlgebra fun c => (q c : PSL2)) a b, w.eval = 1) ∧
      (∀ e j, prescribedReferenceCuffDeck D x P ρ e j ^ F.sign e j =
        physicalAxisTranslation (F.frame e j) (x.val e)) ∧
      (∀ e, F.motion e = oppositeSewingMotion (F.frame e 0) (F.frame e 1) (phase e)) ∧
      Deck Γ.val = generated (F.nativeAlgebra fun c => (q c : PSL2)) ∧
      (∀ i, ∃ d : Deck Γ.val, F.placedAxis (fun c => (q c : PSL2)) (i, 1) = (W[i;d]).val) ∧
      ∀ c, (ρ c).val.hom.range = Deck (componentSurface Γ.val cut (C c)) := by
  classical
  let x : PositiveLengths r := ⟨fun i => Classes.length l.group (κ i),
    fun i => Classes.length_pos l.group (κ i)⟩
  choose M ρ hRep hImage using fun c =>
    original_refined_cut_has_prescribed_marked_piece_of_reference Γ l κ hi hs hd hf β
      c (R c) (P c) (S c)
  obtain ⟨V, frames, σ, _, hPoint, _, _, hSign, hRead⟩ :=
    exists_actual_open_reference_pants_graph_frames
      («D» := D) (P := P) (x := fun _ : Unit => x) (ρ := fun _ => ρ)
      (fun _ => continuous_const) (fun _ => 0) continuous_const ()
  let point : V := ⟨(), hPoint⟩
  let F := frames point
  have hPrim (e j) : prescribedReferenceCuffDeck D x P ρ e j ^ F.sign e j =
      physicalAxisTranslation (F.frame e j) (x.val e) := by
    change prescribedReferenceCuffDeck D x P ρ e j ^ (frames point).sign e j = _
    rw [hSign]
    exact hRead point e j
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
    obtain ⟨d,hLine⟩ := original_refined_prescribed_halfwall_axis_of_reference Γ l κ hi hs hd hf β p
      (R c) (P c) (M c)
    have hD : (d : PSL2) ∈ Deck (componentSurface Γ.val cut (C c)) :=
      (original_refined_cut_chamber_group Γ l κ hi hs hd hf β c) ▸ d.property
    obtain ⟨a,ha,he⟩ := Subgroup.mem_map.mp hD
    refine ⟨a,ha,?_⟩
    rw [←F.axis_exact]
    have hR : prescribedReferenceCuffDeck D x P ρ p.1 p.2 =
        (M c).representation.hom ((P c).generator (prescribedCuffSlot D p.1 p.2)) := by
      unfold prescribedReferenceCuffDeck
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
  let q : Fin (D).components → PSL2 := fun _ => 1
  have hPlace (e : Fin r) (i : Fin 2) :
      F.placedAxis q (e,i) = range (conjugateAxis (F.frame e i)) := by
    simp [ReferencePantsGraphFrames.placedAxis, q]
  have hPlaceCore (c : Fin (D).components) :
      U[C c] = ReferencePantsGraphFrames.placedInterior
        (x := x) (peripheral := P) (ρ := ρ) q c := by
    rw [ReferencePantsGraphFrames.placedInterior]
    change U[C c] = (fun z : ℍ => (1 : PSL2) • z) ''
      interior (CoreCover.coreDomain (ρ c).val.hom.range)
    rw [hCh]
    simp
  have hPlaceGroup (c : Fin (D).components) :
      Deck (componentSurface Γ.val cut (C c)) = (F.nativeAlgebra q).group c := by
    rw [hGroup]
    change (ρ c).val.hom.range = (ρ c).val.hom.range.map (MulAut.conj (1 : PSL2)).toMonoidHom
    ext g
    simp
  obtain ⟨phase, hStep, _⟩ := F.actual_inverse_reference_sewing hPrim q Γ.val cut
    C step (fun e => j e 1) hSimple root
    (original_refined_cut_chamber_labels Γ l κ hi hs hd hf β) hPlaceCore hPlaceGroup hWall
    (fun e => (congrArg ((fun z : ℍ => (step e : PSL2) • z) '' ·) (hPlace e 0)).trans (hLeft e))
    (fun e => (hPlace e 1).trans (hAxis (e,1)))
  let F₀ := F.withPhysicalPhase hPrim phase
  have hMotion (e : Fin r) : F₀.motion e = (step e : PSL2) := by
    simpa [ReferencePantsGraphFrames.forward, q] using hStep e
  obtain ⟨q₀, hRoot, hTree⟩ := placement_on_original_labelled_tree D T hT label hLabel root step
  let Q (c : Fin (D).components) : PSL2 := q₀ c
  have hPlaceTree (e : T.edgeSet) :
      Q a[label e;1] * F₀.motion (label e) = Q a[label e;0] := by
    rw [hMotion]
    exact congrArg Subtype.val (hTree e)
  have hPaths : ∀ a b, ∃ w : Word (F₀.nativeAlgebra Q) a b, w.eval = 1 := by
    apply actual_spanning_tree_identity_words D (F₀.nativeAlgebra Q) (fun _ => rfl)
      (fun _ => rfl) T hT label hLabel
    intro e k
    have hForward : F₀.forward Q (label e) = 1 := by
      rw [ReferencePantsGraphFrames.forward, hPlaceTree, mul_inv_cancel]
    fin_cases k <;> simp [ReferencePantsGraphFrames.nativeAlgebra,
      ReferencePantsGraphFrames.directed, hForward]
  have hDeck := F₀.original_reference_generated_of_deck_placements Γ.val cut C step
    (fun e => j e 1) hSimple root
    (original_refined_cut_chamber_labels Γ l κ hi hs hd hf β) hGroup hWall hMotion q₀
  refine ⟨ρ, phase, F₀, q₀, hRoot, hPlaceTree, hPaths,
    hPrim, (fun _ => rfl), hDeck, ?_, fun c => (hGroup c).symm⟩
  intro e
  refine ⟨q₀ a[e;1] * j e 1, ?_⟩
  change (fun y : ℍ => Q a[e;1] • y) '' range (conjugateAxis (F.frame e 1)) = _
  rw [hAxis (e,1)]
  change (fun y : ℍ => Q a[e;1] • y) ''
    ((fun y : ℍ => (j e 1 : PSL2) • y) '' range (cut e).axis) =
      (fun y : ℍ => (Q a[e;1] * (j e 1 : PSL2)) • y) '' range (cut e).axis
  rw [image_image]
  exact image_congr (fun y _ => (mul_smul _ _ y).symm)

/-- Choose an actual labelled tree on the original connected cut and keep
its original lifts in a common based sewing coordinate. -/
theorem exists_actual_refined_reference_initial_sewing
    (R : Fin (D).components → CofiniteSurfaceGroup)
    (P : ∀ c, PeripheralSystem (R c).val ((D).boundaryCount c))
    (S : ∀ c, ReferencePants (R c) (P c) ((D).genus c)) (root : Fin (D).components) :
    let x : PositiveLengths r := ⟨fun i => Classes.length l.group (κ i),
      fun i => Classes.length_pos l.group (κ i)⟩
    ∃ (ρ : ∀ c, BorderedWP.MarkedRepresentation (P c) ((D).boundaryLengths x.val c))
      (phase : Fin r → ℝ) (F : ReferencePantsGraphFrames D x P ρ phase)
      (q : Fin (D).components → Deck Γ.val) (T : SimpleGraph (Fin (D).components))
      (label : T.edgeSet → Fin r),
      T.IsTree ∧ (∀ e, edgePair D (label e) = e.val) ∧ q root = 1 ∧
      (∀ e, (q a[label e;1] : PSL2) * F.motion (label e) = (q a[label e;0] : PSL2)) ∧
      (∀ a b, ∃ w : Word (F.nativeAlgebra fun c => (q c : PSL2)) a b, w.eval = 1) ∧
      (∀ e j, prescribedReferenceCuffDeck D x P ρ e j ^ F.sign e j =
        physicalAxisTranslation (F.frame e j) (x.val e)) ∧
      (∀ e, F.motion e = oppositeSewingMotion (F.frame e 0) (F.frame e 1) (phase e)) ∧
      Deck Γ.val = generated (F.nativeAlgebra fun c => (q c : PSL2)) ∧
      (∀ i, ∃ d : Deck Γ.val, F.placedAxis (fun c => (q c : PSL2)) (i, 1) = (W[i;d]).val) ∧
      ∀ c, (ρ c).val.hom.range = Deck (componentSurface Γ.val cut (C c)) := by
  obtain ⟨T, _, hT, label, _, hLabel, _, _⟩ := labelled_spanning_tree_placement_of_group D
    (cut_connected l.group κ hi hs hd hf β) root (fun _ => (1 : PSL2))
  obtain ⟨ρ, phase, F, q, h⟩ := exists_actual_refined_reference_initial_sewing_on_tree
    Γ l κ hi hs hd hf β R P S root T hT label hLabel
  exact ⟨ρ, phase, F, q, T, label, hT, hLabel, h⟩

end WP.V5.BoundaryRelabelProposal
