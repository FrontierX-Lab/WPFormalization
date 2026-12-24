import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOriginalAxialTerminalPlacement

/-! Bind the complete axial case to the original terminal isotopy data,
whose representative map is indexed only by the positive interfaces. -/

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FreeLoops WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C

include hf hs hd hz in
/-- The original terminal placement is discharged for every input in
which all original contours have positive homotopy length. The original
representative map supplies the groups of repeated interior and cuff
classes without any additional choices of physical rails. -/
theorem finiteCut_terminalPlacement_of_all_original_axial_contours
    {n : ℕ} (D : Set X) (f : Fin n → ClosedLoop X)
    (hCurves : ∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧
      (f i).trace ⊆ relativeInterior Γ C)
    (hDis : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (hFront : frontier D = ⋃ i, (f i).trace)
    (hPos : ∀ i, (closedPieceLoopInOrbit (f i)).PositiveHomotopyLength)
    (rep : {i // (closedPieceLoopInOrbit (f i)).PositiveHomotopyLength} → Classes.Primitive Γ)
    (hRep : ∀ i, (primitiveLoop Γ (Classes.representative Γ (rep i))).UnorientedFreelyHomotopic
      (closedPieceLoopInOrbit (f i)))
    (S : Finset (Classes.Primitive Γ))
    (hMem : ∀ a, a ∈ S ↔ (∃ i, rep i = a) ∧ ¬ Classes.trace Γ a ⊆ frontier (imageDomain Γ C)) :
    Nonempty (CutTerminalPlacement D f (⋃ a ∈ S, finiteCutTrace Δ hf F hs hd z hz a)) := by
  classical
  let classify (i : Fin n) := rep ⟨i,hPos i⟩
  let classes := Finset.univ.image classify
  let J := {a : Classes.Primitive Γ // a ∈ classes}
  let member (a : J) := {i : Fin n // classify i = a.val}
  have hMember (i : Fin n) : classify i ∈ classes :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  let index : (Σ a : J, member a) ≃ Fin n :=
    {
      toFun := fun p => p.2.val
      invFun := fun i => ⟨⟨classify i,hMember i⟩,⟨i,rfl⟩⟩
      left_inv := by
        rintro ⟨⟨a,ha⟩,⟨i,hi⟩⟩
        change classify i = a at hi
        cases hi
        rfl
      right_inv := fun _ => rfl
    }
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let c (j : Fin (Fintype.card J)) := (e j).val
  let nClass (j : Fin (Fintype.card J)) := Fintype.card (member (e j))
  let eMember (j : Fin (Fintype.card J)) : Fin (nClass j) ≃ member (e j) :=
    (Fintype.equivFin _).symm
  let idx : Fin n ≃ (Σ j : Fin (Fintype.card J), Fin (nClass j)) :=
    ((Equiv.sigmaCongr e eMember).trans index).symm
  have hn (j : Fin (Fintype.card J)) : 0 < nClass j := by
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp (e j).property
    let : Nonempty (member (e j)) := ⟨⟨i,he⟩⟩
    exact Fintype.card_pos
  have hc : Injective c := fun _ _ h => e.injective (Subtype.ext h)
  have hRepClass (j : Fin (Fintype.card J)) (i : Fin (nClass j)) :
      (primitiveLoop Γ (Classes.representative Γ (c j))).UnorientedFreelyHomotopic
        (closedPieceLoopInOrbit (f (idx.symm ⟨j,i⟩))) := by
    have he : classify (idx.symm ⟨j,i⟩) = c j := (eMember j i).property
    rw [← he]
    exact hRep ⟨idx.symm ⟨j,i⟩,hPos _⟩
  have hS (a : Classes.Primitive Γ) :
      a ∈ S ↔ (∃ j, c j = a) ∧ ¬ Classes.trace Γ a ⊆ frontier (imageDomain Γ C) := by
    rw [hMem]
    refine and_congr_left (fun _ => ?_)
    constructor
    · rintro ⟨i,hi⟩
      let j := e.symm ⟨classify i.val,hMember i.val⟩
      exact ⟨j,(congrArg Subtype.val (e.apply_symm_apply _)).trans hi⟩
    · rintro ⟨j,hj⟩
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp (e j).property
      exact ⟨⟨i,hPos i⟩,he.trans hj⟩
  exact finiteCut_terminalPlacement_of_original_axial_classes Δ hf F hs hd z hz nClass hn idx
    D f hFront (fun i => (hCurves i).1) (fun i => (hCurves i).2.1) (fun i => (hCurves i).2.2)
    hDis c hc hRepClass S hS

end WP.Spectral.RelativeGeodesic
