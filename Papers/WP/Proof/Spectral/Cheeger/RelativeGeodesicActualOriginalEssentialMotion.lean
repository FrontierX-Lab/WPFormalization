import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAxialCuspTerminalMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAlignedCuspLifts

/-! Construct the complete original terminal placement when every contour
has nontrivial homotopy class, including arbitrary mixtures of axial and
peripheral components. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

private structure ContourClassIndices {ι α : Type*} (classify : ι → α) where
  count : ℕ
  size : Fin count → ℕ
  key : Fin count → α
  positive : ∀ j, 0 < size j
  injective : Injective key
  index : ι ≃ (Σ j : Fin count, Fin (size j))
  key_eq : ∀ j i, classify (index.symm ⟨j,i⟩) = key j

private def contourClassIndices {ι α : Type*} [Fintype ι] (classify : ι → α) :
    ContourClassIndices classify := by
  classical
  let classes := Finset.univ.image classify
  let J := {a : α // a ∈ classes}
  let member (a : J) := {i : ι // classify i = a.val}
  have hMember (i : ι) : classify i ∈ classes :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  let index : (Σ a : J, member a) ≃ ι := {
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
  let n (j : Fin (Fintype.card J)) := Fintype.card (member (e j))
  let eMember (j : Fin (Fintype.card J)) : Fin (n j) ≃ member (e j) :=
    (Fintype.equivFin _).symm
  refine ⟨Fintype.card J,n,(fun j => (e j).val),?_,fun _ _ h => e.injective (Subtype.ext h),
    ((Equiv.sigmaCongr e eMember).trans index).symm,fun j i => (eMember j i).property⟩
  intro j
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp (e j).property
  let : Nonempty (member (e j)) := ⟨⟨i,he⟩⟩
  exact Fintype.card_pos

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ
local notation "X" => Space Γ C

private theorem cast_axial_terminal_block_fields {n : ℕ} {f g : Fin n → ClosedLoop X}
    {a : Classes.Primitive Γ} (h : f = g) (B : AxialClassTerminalBlock g a) :
    let B' : AxialClassTerminalBlock f a := h.symm ▸ B
    B'.initialMotion = B.initialMotion ∧ B'.region = B.region := by
  cases h
  exact ⟨rfl,rfl⟩

private theorem cast_cusp_terminal_block_fields {n : ℕ} {f g : Fin n → ClosedLoop X}
    (h : f = g) (B : CuspClassTerminalBlock g) :
    let B' : CuspClassTerminalBlock f := h.symm ▸ B
    B'.initialMotion = B.initialMotion ∧ B'.region = B.region := by
  cases h
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 3500000 in
-- Preserve the source parameter through both finite partitions and their dependent reindexing.
include hf hs hd hz in
/-- The original geometric data determine every terminal component for
a finite family of non-null original contours. -/
theorem exists_actual_terminal_motion_of_original_nonnull_contours
    {ι : Type} [Fintype ι] (f : ι → ClosedLoop X)
    (hCurves : ∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧
      (f i).trace ⊆ relativeInterior Γ C)
    (hDis : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (hNonNull : ∀ i, basedClass (closedPieceLoopInOrbit (f i)) ≠ 1)
    (rep : {i // (closedPieceLoopInOrbit (f i)).PositiveHomotopyLength} → Classes.Primitive Γ)
    (hRep : ∀ i, (primitiveLoop Γ (Classes.representative Γ (rep i))).UnorientedFreelyHomotopic
      (closedPieceLoopInOrbit (f i)))
    (S : Finset (Classes.Primitive Γ))
    (hMem : ∀ a, a ∈ S ↔ (∃ i, rep i = a) ∧ ¬ Classes.trace Γ a ⊆ frontier (imageDomain Γ C)) :
    ∃ ignored : Set X, ignored ⊆ boundary Γ C ∧ IsClosed ignored ∧
      Nonempty (ComponentwiseCutTerminalMotion f (⋃ a ∈ S, finiteCutTrace Δ hf F hs hd z hz a) ignored) := by
  classical
  let isAx (i : ι) := (closedPieceLoopInOrbit (f i)).PositiveHomotopyLength
  let IAx := {i // isAx i}
  let ICusp := {i // ¬ isAx i}
  have hEach (i : ICusp) := exists_actual_original_positive_aligned_cusp_lift Δ F z hz
    (f i.val) (hCurves i.val).1 (hCurves i.val).2.1 (hCurves i.val).2.2 (hNonNull i.val) i.property
  choose first q₀ reverse₀ hSmooth₀ hReg₀ hSimple₀ hDeck₀ hProj₀ hInside₀ hTrace₀ using hEach
  let ax := contourClassIndices (rep : IAx → Classes.Primitive Γ)
  let cusp := contourClassIndices (first : ICusp → ParabolicCuspClass Γ)
  let axFin : Fin (Fintype.card IAx) ≃ IAx := (Fintype.equivFin IAx).symm
  let axIndex := axFin.trans ax.index
  let both := (Equiv.sumCompl isAx).symm.trans (Equiv.sumCongr ax.index cusp.index)
  let fAx (i : Fin (Fintype.card IAx)) := f (axFin i).val
  let source (j : Fin cusp.count) (i : Fin (cusp.size j)) := cusp.index.symm ⟨j,i⟩
  let fCusp (j : Fin cusp.count) (i : Fin (cusp.size j)) := f (source j i).val
  let q (j : Fin cusp.count) (i : Fin (cusp.size j)) := q₀ (source j i)
  let rev (j : Fin cusp.count) (i : Fin (cusp.size j)) := reverse₀ (source j i)
  have hAxRep (j : Fin ax.count) (i : Fin (ax.size j)) :
      (primitiveLoop Γ (Classes.representative Γ (ax.key j))).UnorientedFreelyHomotopic
        (closedPieceLoopInOrbit (fAx (axIndex.symm ⟨j,i⟩))) := by
    change (primitiveLoop Γ (Classes.representative Γ (ax.key j))).UnorientedFreelyHomotopic
      (closedPieceLoopInOrbit (f ((axFin (axFin.symm (ax.index.symm ⟨j,i⟩)) : IAx)).val))
    rw [axFin.apply_symm_apply, ← ax.key_eq j i]
    exact hRep (ax.index.symm ⟨j,i⟩)
  have hAxDis : Pairwise (fun i j => Disjoint (fAx i).trace (fAx j).trace) :=
    fun _ _ he => hDis (fun h => he (axFin.injective (Subtype.ext h)))
  have hRead (j : Fin cusp.count) (i : Fin (cusp.size j)) :
      range (π ∘ q j i) = (closedPieceLoopInOrbit (fCusp j i)).trace := hTrace₀ (source j i)
  have hOrbitDis :
      Pairwise (fun i j => Disjoint (closedPieceLoopInOrbit (f i)).trace
        (closedPieceLoopInOrbit (f j)).trace) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    exact disjoint_left.mp (hDis hij) (mem_range_self s) ⟨t,Subtype.ext ht⟩
  have hCuspDis : Pairwise (fun u v : (Σ j : Fin cusp.count, Fin (cusp.size j)) =>
      Disjoint (range (π ∘ q u.1 u.2)) (range (π ∘ q v.1 v.2))) := by
    intro u v huv
    rw [hRead, hRead]
    exact hOrbitDis fun h => huv (cusp.index.symm.injective (Subtype.ext h))
  have hAxCusp (j : Fin cusp.count) (i : Fin (cusp.size j)) (l : Fin (Fintype.card IAx)) :
      Disjoint (range (π ∘ q j i)) (closedPieceLoopInOrbit (fAx l)).trace := by
    rw [hRead]
    exact hOrbitDis fun he => (source j i).property (he ▸ (axFin l).property)
  have hD (j : Fin cusp.count) (i : Fin (cusp.size j)) (t : ℝ) :
      q j i (t + 1) = positiveCuspDeck Γ (cusp.key j) • q j i t := by
    rw [← cusp.key_eq j i]
    exact hDeck₀ (source j i) t
  obtain ⟨M,Ax,Cusp,hAx,hCusp,hAxRegion,hCuspRegion,hCross⟩ :=
    exists_actual_original_axial_cusp_terminal_blocks Δ F hs hd z hz ax.size ax.positive
      cusp.size axIndex fAx ax.key ax.injective
      (fun i => (hCurves (axFin i).val).1) (fun i => (hCurves (axFin i).val).2.1)
      (fun i => (hCurves (axFin i).val).2.2) hAxDis hAxRep
      fCusp cusp.key cusp.injective q rev
      (fun j i => hSmooth₀ (source j i)) (fun j i => hReg₀ (source j i))
      (fun j i => hSimple₀ (source j i)) hD (fun j i => hProj₀ (source j i))
      (fun j i => hInside₀ (source j i)) hCuspDis hAxCusp
  have hAxFun (j : Fin ax.count) :
      (fun i => f (both.symm (Sum.inl ⟨j,i⟩))) = (fun i => fAx (axIndex.symm ⟨j,i⟩)) := by
    funext i
    change f (ax.index.symm ⟨j,i⟩).val = f (axFin (axFin.symm (ax.index.symm ⟨j,i⟩))).val
    rw [axFin.apply_symm_apply]
  have hCuspFun (j : Fin cusp.count) : (fun i => f (both.symm (Sum.inr ⟨j,i⟩))) = fCusp j := by
    funext i
    rfl
  let Ax' (j : Fin ax.count) :
      AxialClassTerminalBlock (fun i => f (both.symm (Sum.inl ⟨j,i⟩))) (ax.key j) :=
    (hAxFun j).symm ▸ Ax j
  let Cusp' (j : Fin cusp.count) :
      CuspClassTerminalBlock (fun i => f (both.symm (Sum.inr ⟨j,i⟩))) := (hCuspFun j).symm ▸ Cusp j
  have hAxRead (j : Fin ax.count) :
      (Ax' j).initialMotion = (Ax j).initialMotion ∧ (Ax' j).region = (Ax j).region :=
    cast_axial_terminal_block_fields Δ F z (hAxFun j) (Ax j)
  have hCuspRead (j : Fin cusp.count) :
      (Cusp' j).initialMotion = (Cusp j).initialMotion ∧ (Cusp' j).region = (Cusp j).region :=
    cast_cusp_terminal_block_fields Δ F z (hCuspFun j) (Cusp j)
  refine exists_actual_axial_cusp_terminal_motion_of_blocks Δ hf F hs hd z hz
    ax.size cusp.size both f ax.key M Ax' Cusp'
    (fun j => (hAxRead j).1.trans (hAx j)) (fun j => (hCuspRead j).1.trans (hCusp j)) ?_ ?_ ?_ S ?_
  · intro k i j he
    rw [(hAxRead i).2,(hAxRead j).2]
    exact hAxRegion k he
  · intro k i j he
    rw [(hCuspRead i).2,(hCuspRead j).2]
    exact hCuspRegion k he
  · intro k i j
    rw [(hAxRead i).2,(hCuspRead j).2]
    exact hCross k i j
  · intro b
    rw [hMem]
    refine and_congr_left (fun _ => ?_)
    constructor
    · rintro ⟨i,hi⟩
      let j := (ax.index i).1
      have he := ax.key_eq j (ax.index i).2
      rw [ax.index.symm_apply_apply] at he
      exact ⟨j,he.symm.trans hi⟩
    · rintro ⟨j,hj⟩
      exact ⟨ax.index.symm ⟨j,⟨0,ax.positive j⟩⟩,(ax.key_eq j _).trans hj⟩

end WP.Spectral.RelativeGeodesic
