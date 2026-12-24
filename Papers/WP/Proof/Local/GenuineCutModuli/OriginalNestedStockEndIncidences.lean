import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNestedStockPeripheral
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNestedNativeRetainedSide
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNestedNativeFineSides
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeSideTransportBetween

/-! The marked stock cusps of one actual child read its original
ambient cusp labels and its actual retained signed half-side labels. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r k : ℕ}
  (P : PeripheralSystem R.val n) (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤) (ι : Fin k ↪ Fin r)

local notation "Γ" => R.val
local notation "B" => nativeReferencePSLAxis Γ l ∘ κ
local notation "A" => nativeReferencePSLAxis Γ l ∘ (κ ∘ ι)
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "gi" => hi.comp ι.injective
local notation "gs" => fun i : Fin k => hs (ι i)
local notation "gd" => fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "Q" => cutData l.group (κ ∘ ι) gi gs gd hf β
local notation "V" c:max => originalNativeRegluingChamber R l P (κ ∘ ι) gi gs gd hf c
local notation "U" c:max => CutTree.componentRegion Γ A (V c)
local notation "G" c:max => componentSurface Γ A (V c)
local notation "J" c:max => Subgroup.inclusion (subgroupPSL_le Γ (CutTree.componentStabilizer Γ A (V c)))
local notation "N" => originalNativeNumberedDownstairsVertex R l P κ hi hs hd hf

variable (R₀ : CofiniteSurfaceGroup) (l₀ : SL2Lift (Deck R₀.val))
  [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ] {q : ℕ}
  (a : Fin q → PSLAxis R₀.val) (ha : IsSimpleCut R₀.val a)

local notation "F₀" => orderedCut l₀.group (prescribedNativeTuple R₀.val l₀ a)
local notation "N₀" => originalNativeCutDownstairsVertexEquiv R₀.val l₀ a

/-- A marked stock cusp carried by the original ambient parabolic reads
the actual ambient fine cusp vertex in the literal cut catalogue. -/
theorem original_nested_stock_cusp_incidence (c : Fin (Q).components)
    (b : Fin q → PSLAxis (G c)) (hb : IsSimpleCut (G c) b)
    (f : Deck R₀.val ≃* Deck (G c)) (E : Vertex R₀.val a ≃ Vertex (G c) b)
    (hE : ∀ d u, E (componentAction R₀.val a d u) = componentAction (G c) b (f d) (E u))
    (hCoarse : CutTree.cutOpen Γ B ⊆ CutTree.cutOpen Γ A)
    (hCut : ∀ z ∈ U c, z ∈ CutTree.cutOpen Γ B ↔ z ∈ CutTree.cutOpen (G c) b)
    (hMeet : ∀ u : Vertex (G c) b, (U c ∩ CutTree.componentRegion (G c) b u).Nonempty)
    (read : DownstairsVertex (G c) b → Fin (D).components)
    (hRead : ∀ u w, CutTree.componentRegion Γ B w = U c ∩ CutTree.componentRegion (G c) b u →
      read (downstairsComponent (G c) b u) = N (downstairsComponent Γ B w))
    (p : primitiveParabolics l₀.group) (hp : IsParabolicPSL (l₀.equivalence p.val : PSL2))
    (j : Fin n) (hj : pslConjugateOrInverse (P.generator j) ((J c) (f (l₀.equivalence p.val)))) :
    read (originalTransportedDownstairsEquiv R₀.val (G c) a b ha hb f E hE
      (N₀ (cuspVertex l₀.group F₀ (Quotient.mk (parabolicCuspSetoid l₀.group) p)))) = (D).cuspVertex j := by
  let d := f (l₀.equivalence p.val)
  have hSelf : pslConjugateOrInverse d d := ⟨1,Or.inl (by simp)⟩
  obtain ⟨u,w,hU,hFix,hRegion,hDeck⟩ := original_nested_stock_peripheral_placement Γ A (V c) B R₀
    a b ha hb f E hE l₀ hCoarse hCut hMeet p hp d hSelf
  have hFix' : componentAction Γ B ((J c) d) w = w :=
    (original_nested_fine_deck_fixes_iff Γ A (V c) b B u w hDeck d).mpr hFix
  rw [hU,hRead u w hRegion]
  exact originalNativeNumberedDownstairsVertex_of_cusp_word R l P κ hi hs hd hf j w ((J c) d) hj hFix'

/-- Both half-sides of each inherited stock cuff land at the two exact
signed native ambient fine vertices, with one reversal bit per cuff. -/
theorem original_nested_stock_internal_incidence (c : Fin (Q).components)
    (b : Fin q → PSLAxis (G c)) (hb : IsSimpleCut (G c) b)
    (f : Deck R₀.val ≃* Deck (G c)) (E : Vertex R₀.val a ≃ Vertex (G c) b)
    (hE : ∀ d u, E (componentAction R₀.val a d u) = componentAction (G c) b (f d) (E u))
    (hWord : ∀ i, (b i).deck = f (a i).deck)
    (hIncident : ∀ (u : Vertex R₀.val a) (L : LiftedWall R₀.val a),
      L.val ⊆ frontier (CutTree.componentRegion R₀.val a u) ↔
        (originalTransportedWallEquiv R₀.val (G c) a b ha hb f hWord L).val ⊆
          frontier (CutTree.componentRegion (G c) b (E u)))
    (m : SL2Lift (Deck (G c))) [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
    (ρ : Fin q ↪ Fin r) (d : Fin q → Deck Γ)
    (hWall : ∀ i, (orderedLiftedWall (G c) b i 1).val = (orderedLiftedWall Γ B (ρ i) (d i)).val)
    (hInside : ∀ i, range (b i).axis ⊆ U c)
    (hCoarse : CutTree.cutOpen Γ B ⊆ CutTree.cutOpen Γ A)
    (hCut : ∀ z ∈ U c, z ∈ CutTree.cutOpen Γ B ↔ z ∈ CutTree.cutOpen (G c) b)
    (read : DownstairsVertex (G c) b → Fin (D).components)
    (hRead : ∀ u w, CutTree.componentRegion Γ B w = U c ∩ CutTree.componentRegion (G c) b u →
      read (downstairsComponent (G c) b u) = N (downstairsComponent Γ B w)) :
    let a₀ := prescribedNativeTuple R₀.val l₀ a
    let hA := prescribedNativeTuple_simple_disjoint R₀.val l₀ a ha
    ∃ ε : Fin q → Bool, ∀ (i : Fin q) (j : Fin 2),
      read (originalTransportedDownstairsEquiv R₀.val (G c) a b ha hb f E hE
        (N₀ (sideVertex l₀.group a₀ hA.1 hA.2.1 hA.2.2 (i,j)))) =
          (D).edgeVertex (ρ i,if ε i then j.rev else j) := by
  intro a₀ hA
  let T₀ := originalTransportedDownstairsEquiv R₀.val (G c) a b ha hb f E hE
  let read₀ := (N).symm ∘ read
  have hRead₀ (u : Vertex (G c) b) (w : Vertex Γ B)
      (h : CutTree.componentRegion Γ B w = U c ∩ CutTree.componentRegion (G c) b u) :
      read₀ (downstairsComponent (G c) b u) = downstairsComponent Γ B w := by
    change (N).symm (read (downstairsComponent (G c) b u)) = _
    rw [hRead u w h,Equiv.symm_apply_apply]
  obtain ⟨ε₁,hSide₁⟩ := original_nested_native_fine_side_transport Γ A (V c) b B hb
    (nativeReferencePSLAxes_simple Γ l κ hs hd) m l ρ d hWall hInside hCoarse hCut read₀ hRead₀
  obtain ⟨ε₀,hSide₀⟩ := originalTransportedNativeVertexEquiv_sideVertex R₀.val (G c) a b ha hb
    f hWord E hE l₀ m hIncident
  refine ⟨fun i => (ε₀ i ^^ ε₁ i),fun i j => ?_⟩
  let j₀ := if ε₀ i then j.rev else j
  let j₁ := if ε₁ i then j₀.rev else j₀
  let b₀ := prescribedNativeTuple (G c) m b
  let hB := prescribedNativeTuple_simple_disjoint (G c) m b hb
  let N₁ := originalNativeCutDownstairsVertexEquiv (G c) m b
  have h₀ : T₀ (N₀ (sideVertex l₀.group a₀ hA.1 hA.2.1 hA.2.2 (i,j))) =
      N₁ (sideVertex m.group b₀ hB.1 hB.2.1 hB.2.2 (i,j₀)) := by
    have hh := congrArg N₁ (hSide₀ i j)
    change N₁ (N₁.symm (T₀ (N₀ (sideVertex l₀.group a₀ hA.1 hA.2.1 hA.2.2 (i,j))))) = _ at hh
    rwa [Equiv.apply_symm_apply] at hh
  have h₁ := congrArg N (hSide₁ i j₀)
  let H := prescribedNativeTuple_simple_disjoint Γ l B (nativeReferencePSLAxes_simple Γ l κ hs hd)
  change N ((N).symm (read (N₁ (sideVertex m.group b₀ hB.1 hB.2.1 hB.2.2 (i,j₀))))) =
    N (originalNativeCutDownstairsVertexEquiv Γ l B
      (sideVertex l.group (prescribedNativeTuple Γ l B) H.1 H.2.1 H.2.2 (ρ i,j₁))) at h₁
  rw [Equiv.apply_symm_apply,originalNativeNumberedDownstairsVertex_of_native_half_side R l P κ hi hs hd hf] at h₁
  change read (T₀ (N₀ (sideVertex l₀.group a₀ hA.1 hA.2.1 hA.2.2 (i,j)))) = _
  rw [h₀,h₁]
  cases h₀' : ε₀ i <;> cases h₁' : ε₁ i <;> simp [j₀,j₁,h₀',h₁']

variable (i : Fin k) (s : Fin 2)

local notation "c₀" => (Q).edgeVertex (i,s)
local notation "d₀" => FiniteCut.OppositeRegluing.sideDeck l.group (κ ∘ ι) gi gs gd hf β i s

/-- A stock cusp marked by an actual retained half-wall reads that same
signed ambient fine incidence, including both incidences of a self-seam. -/
theorem original_nested_stock_retained_incidence
    (b : Fin q → PSLAxis (G c₀)) (hb : IsSimpleCut (G c₀) b)
    (f : Deck R₀.val ≃* Deck (G c₀)) (E : Vertex R₀.val a ≃ Vertex (G c₀) b)
    (hE : ∀ d u, E (componentAction R₀.val a d u) = componentAction (G c₀) b (f d) (E u))
    (hCoarse : CutTree.cutOpen Γ B ⊆ CutTree.cutOpen Γ A)
    (hCut : ∀ z ∈ U c₀, z ∈ CutTree.cutOpen Γ B ↔ z ∈ CutTree.cutOpen (G c₀) b)
    (hMeet : ∀ u : Vertex (G c₀) b, (U c₀ ∩ CutTree.componentRegion (G c₀) b u).Nonempty)
    (read : DownstairsVertex (G c₀) b → Fin (D).components)
    (hRead : ∀ u w, CutTree.componentRegion Γ B w = U c₀ ∩ CutTree.componentRegion (G c₀) b u →
      read (downstairsComponent (G c₀) b u) = N (downstairsComponent Γ B w))
    (p : primitiveParabolics l₀.group) (hp : IsParabolicPSL (l₀.equivalence p.val : PSL2))
    (d : Deck (G c₀)) (hWord : pslConjugateOrInverse (f (l₀.equivalence p.val)) d)
    (hFrame : (d : PSL2) = ((l.equivalence d₀ * (B (ι i)).deck * (l.equivalence d₀)⁻¹ : Deck Γ) : PSL2)) :
    read (originalTransportedDownstairsEquiv R₀.val (G c₀) a b ha hb f E hE
      (N₀ (cuspVertex l₀.group F₀ (Quotient.mk (parabolicCuspSetoid l₀.group) p)))) = (D).edgeVertex (ι i,s) := by
  obtain ⟨u,w,hU,hFix,hRegion,hDeck⟩ := original_nested_stock_peripheral_placement Γ A (V c₀) B R₀
    a b ha hb f E hE l₀ hCoarse hCut hMeet p hp d hWord
  rw [hU,hRead u w hRegion]
  exact original_nested_native_retained_half_side R l P κ hi hs hd hf ι i s b u w hRegion hDeck d hFix hFrame

end WP.V5.GenuineChildCut
