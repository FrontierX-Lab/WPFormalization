import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge ConvexDomain GlobalFactory IntrinsicBoundary
open WP.External WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

def orderedCut {k : ℕ} (κ : Fin k → Classes.Primitive Δ) : Finset (Classes.Primitive Δ) :=
  by classical exact Finset.univ.image κ

def orderedCutEquiv {k : ℕ} (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ) :
    Fin k ≃ orderedCut Δ κ := by
  classical
  refine Equiv.ofBijective (fun e => ⟨κ e, ?_⟩) ?_
  · exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
  · constructor
    · intro a b he
      exact hi (congrArg Subtype.val he)
    · intro c
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp c.property
      exact ⟨e, Subtype.ext he⟩

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem orderedCut_simple {k : ℕ} (κ : Fin k → Classes.Primitive Δ)
    (hκ : ∀ e, Set.InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
      (Ico 0 (Classes.length Δ (κ e)))) :
    ∀ c ∈ orderedCut Δ κ, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)) := by
  classical
  intro c hc
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hc
  exact hκ e

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem orderedCut_disjoint {k : ℕ} (κ : Fin k → Classes.Primitive Δ)
    (hκ : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j))) :
    ∀ c ∈ orderedCut Δ κ, ∀ d ∈ orderedCut Δ κ, c ≠ d →
      Disjoint (Classes.trace Δ c) (Classes.trace Δ d) := by
  classical
  intro c hc d hd hcd
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
  exact hκ i j (fun he => hcd (congrArg κ he))

variable {k n : ℕ} (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
variable (hs : ∀ e, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
  (Ico 0 (Classes.length Δ (κ e))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "V" => Components Δ F
local notation "Γ" v:max => groupAt Δ F v
local notation "C" v:max => pieceDomain Δ F (GlobalFactory.lift Δ F v)

/-- Ordered edge labels retain both original signed sides, including loops. -/
def markedSideEquiv :
    (Σ v : V, ConnectedComponents (boundary (Γ v) (C v))) ≃ Fin k × Fin 2 :=
  (globalSideEquiv Δ F hS hD).trans
    (Equiv.prodCongr (orderedCutEquiv Δ κ hi).symm finTwoEquiv.symm)

theorem markedSideEquiv_forward (v : V) (q : ConnectedComponents (boundary (Γ v) (C v))) :
    κ (markedSideEquiv Δ κ hi hs hd ⟨v, q⟩).1 =
      (finiteCutSideEmbedding Δ F hS hD (GlobalFactory.lift Δ F v) (lift_mem Δ F v) q).1.val :=
  by
    change κ ((orderedCutEquiv Δ κ hi).symm
      (finiteCutSideEmbedding Δ F hS hD (GlobalFactory.lift Δ F v) (lift_mem Δ F v) q).1) = _
    exact congrArg Subtype.val ((orderedCutEquiv Δ κ hi).apply_symm_apply _)

def sideVertex (e : Fin k × Fin 2) : V := (markedSideEquiv Δ κ hi hs hd).symm e |>.1

def sideFiberEquiv (v : V) : ConnectedComponents (boundary (Γ v) (C v)) ≃
    {e : Fin k × Fin 2 // sideVertex Δ κ hi hs hd e = v} :=
  Equiv.ofBijective
    (fun q => ⟨markedSideEquiv Δ κ hi hs hd ⟨v, q⟩, by
      dsimp only [sideVertex]
      rw [(markedSideEquiv Δ κ hi hs hd).symm_apply_apply]⟩) (by
    constructor
    · intro a b he
      have h := (markedSideEquiv Δ κ hi hs hd).injective (congrArg Subtype.val he)
      cases h
      rfl
    · rintro ⟨e, he⟩
      rcases hq : (markedSideEquiv Δ κ hi hs hd).symm e with ⟨w, q⟩
      have hw : w = v := by
        change ((markedSideEquiv Δ κ hi hs hd).symm e).1 = v at he
        rw [hq] at he
        exact he
      subst w
      refine ⟨q, Subtype.ext ?_⟩
      change markedSideEquiv Δ κ hi hs hd ⟨v, q⟩ = e
      rw [← hq, (markedSideEquiv Δ κ hi hs hd).apply_symm_apply])

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "α" => componentIndex Δ F hf hS hD
local notation "B" v:max => bordered Δ F hf hS hD v
local notation "SΔ" => CompleteFiniteType.completeBorderedGeometry Δ hf

/-- The original four-field cut object on the actual finite components and actual genus. -/
def cutData : MulticurveCutData n k where
  components := Nat.card V
  genus a := (B ((α).symm a)).genus
  cuspVertex j := α (GlobalFactory.cuspVertex Δ F (β j))
  edgeVertex e := α (sideVertex Δ κ hi hs hd e)

def componentEquiv : V ≃ Fin (cutData Δ κ hi hs hd hf β).components := α

def pieceAt (a : Fin (cutData Δ κ hi hs hd hf β).components) : IntrinsicPiece SΔ :=
  piece Δ F hf hS hD ((α).symm a)

theorem pieceAt_image (a : Fin (cutData Δ κ hi hs hd hf β).components) :
    (pieceAt Δ κ hi hs hd hf β a).point ''
      intrinsicInterior (pieceAt Δ κ hi hs hd hf β a).model =
      {p | ∃ hp : p ∈ complement Δ F,
        componentEquiv Δ κ hi hs hd hf β (ConnectedComponents.mk ⟨p, hp⟩) = a} := by
  rw [pieceAt, piece_image]
  ext p
  simp only [mem_ofPred_eq]
  exact exists_congr fun _ => (α).eq_symm_apply

theorem pieceAt_genus (a : Fin (cutData Δ κ hi hs hd hf β).components) :
    (pieceAt Δ κ hi hs hd hf β a).model.genus = (cutData Δ κ hi hs hd hf β).genus a := rfl

def cuspEquiv (a : Fin (cutData Δ κ hi hs hd hf β).components) :
    Fin (pieceAt Δ κ hi hs hd hf β a).model.cusps ≃
      {j : Fin n // (cutData Δ κ hi hs hd hf β).cuspVertex j = a} :=
  (markedIntrinsicCuspEquiv Δ F hS hD hf β ((α).symm a)).trans
    (Equiv.subtypeEquivRight fun _ => (α).eq_symm_apply)

def halfSideEquiv (a : Fin (cutData Δ κ hi hs hd hf β).components) :
    Fin (pieceAt Δ κ hi hs hd hf β a).model.boundaries ≃
      {e : Fin k × Fin 2 // (cutData Δ κ hi hs hd hf β).edgeVertex e = a} :=
  (physicalIndex Δ F (GlobalFactory.lift Δ F ((α).symm a)) (lift_mem Δ F ((α).symm a)) hf hS
    hD).trans
    ((sideFiberEquiv Δ κ hi hs hd ((α).symm a)).trans
      (Equiv.subtypeEquivRight fun _ => (α).eq_symm_apply))

theorem halfSideEquiv_forward (a : Fin (cutData Δ κ hi hs hd hf β).components)
    (j : Fin (pieceAt Δ κ hi hs hd hf β a).model.boundaries) :
    (halfSideEquiv Δ κ hi hs hd hf β a j).val =
      markedSideEquiv Δ κ hi hs hd ⟨(α).symm a,
        physicalIndex Δ F (GlobalFactory.lift Δ F ((α).symm a))
          (lift_mem Δ F ((α).symm a)) hf hS hD j⟩ := rfl

theorem boundary_eq (a : Fin (cutData Δ κ hi hs hd hf β).components)
    (j : Fin (pieceAt Δ κ hi hs hd hf β a).model.boundaries) :
    (pieceAt Δ κ hi hs hd hf β a).primitiveProjection
      ((pieceAt Δ κ hi hs hd hf β a).boundary.curve j) =
        κ (halfSideEquiv Δ κ hi hs hd hf β a j).val.1 := by
  change ambientPrimitiveImage Δ F (GlobalFactory.lift Δ F ((α).symm a))
    (lift_mem Δ F ((α).symm a)) hS hD
      ((boundaryRealization Δ F (GlobalFactory.lift Δ F ((α).symm a))
        (lift_mem Δ F ((α).symm a)) hf hS hD).curve j) = _
  rw [boundary_projection_original]
  exact (markedSideEquiv_forward Δ κ hi hs hd _ _).symm

theorem cuspEquiv_forward (a : Fin (cutData Δ κ hi hs hd hf β).components)
    (j : Fin (pieceAt Δ κ hi hs hd hf β a).model.cusps) :
    β (cuspEquiv Δ κ hi hs hd hf β a j).val =
      finiteCutCuspClassMap Δ F (GlobalFactory.lift Δ F ((α).symm a)) (lift_mem Δ F ((α).symm a))
        (intrinsicCuspIndex Δ F hS hD hf ((α).symm a) j) :=
  markedIntrinsicCuspEquiv_forward Δ F hS hD hf β ((α).symm a) j

theorem regionAt (a : Fin (cutData Δ κ hi hs hd hf β).components) :
    IntrinsicRegionData SΔ (pieceAt Δ κ hi hs hd hf β a) :=
  region Δ F hf hS hD ((α).symm a)

theorem boundaryDataAt (a : Fin (cutData Δ κ hi hs hd hf β).components) :
    IntrinsicBoundaryData SΔ (pieceAt Δ κ hi hs hd hf β a) :=
  boundaryData Δ F hf hS hD ((α).symm a)

theorem pieceAt_fields (a : Fin (cutData Δ κ hi hs hd hf β).components) :
    (pieceAt Δ κ hi hs hd hf β a).model = B ((α).symm a) ∧
      (pieceAt Δ κ hi hs hd hf β a).double = doubled Δ F hf hS hD ((α).symm a) ∧
      (pieceAt Δ κ hi hs hd hf β a).point =
        closedPieceAmbientMap Δ F (GlobalFactory.lift Δ F ((α).symm a)) ∧
      (cellular Δ F hf hS hD ((α).symm a)).Carrier =
        finiteCutCompactCore Δ F (GlobalFactory.lift Δ F ((α).symm a)) (lift_mem Δ F ((α).symm
          a)) :=
  ⟨rfl, rfl, rfl, rfl⟩

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
