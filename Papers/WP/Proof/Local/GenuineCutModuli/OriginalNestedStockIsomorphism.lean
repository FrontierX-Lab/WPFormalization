import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNestedStockEndIncidences
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChildPantsIncidenceAssembly
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMaximalFineCutPants

/-! The stock pullback of the actual inherited internal cut has the
original prescribed labelled pants diagram once the native parent
fibre is read in the refined diagram. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4500

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding WP.V5.Local.Statements
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal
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
local notation "frame" i:max s:max => FiniteCut.OppositeRegluing.sideDeck l.group (κ ∘ ι) gi gs gd hf β i s

variable (R₀ : CofiniteSurfaceGroup) (l₀ : SL2Lift (Deck R₀.val))
  [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ] {m g : ℕ} (st : WP.Stable g m)
  (P₀ : PeripheralSystem R₀.val m) (base : ReferencePants R₀ P₀ g)

local notation "hF" => actual_reference_native_finite_area R₀ l₀
local notation "beta₀" => peripheralCuspClassEquiv R₀.val l₀ P₀
local notation "stockTuple" a:max => prescribedNativeTuple R₀.val l₀ a
local notation "stockSimple" a:max ha:max => prescribedNativeTuple_simple_disjoint R₀.val l₀ a ha
local notation "stockDescriptor" a:max ha:max => cutData l₀.group (stockTuple a)
  (stockSimple a ha).1 (stockSimple a ha).2.1 (stockSimple a ha).2.2 hF beta₀

include st base in
/-- Matching the actual original ends and signed internal incidences
with the literal refined parent fibre identifies the pulled-back stock
cut with the prescribed full labelled pants diagram. -/
theorem original_inherited_stock_isomorphism_from_labelled_fibre
    (a : Fin (pantsDimension g m) → PSLAxis R₀.val) (ha : IsSimpleCut R₀.val a)
    (c : Fin (Q).components)
    (b : Fin (pantsDimension g m) → PSLAxis (G c)) (hb : IsSimpleCut (G c) b)
    (f : Deck R₀.val ≃* Deck (G c)) (E : Vertex R₀.val a ≃ Vertex (G c) b)
    (hE : ∀ d u, E (componentAction R₀.val a d u) = componentAction (G c) b (f d) (E u))
    (hWord : ∀ i, (b i).deck = f (a i).deck)
    (hIncident : ∀ (u : Vertex R₀.val a) (L : LiftedWall R₀.val a),
      L.val ⊆ frontier (CutTree.componentRegion R₀.val a u) ↔
        (originalTransportedWallEquiv R₀.val (G c) a b ha hb f hWord L).val ⊆
          frontier (CutTree.componentRegion (G c) b (E u)))
    (l_c : SL2Lift (Deck (G c))) [DiscreteTopology l_c.group] [IsCancelSMul l_c.group ℍ]
    (ρ : Fin (pantsDimension g m) ↪ Fin r) (d : Fin (pantsDimension g m) → Deck Γ)
    (hWall : ∀ i, (orderedLiftedWall (G c) b i 1).val = (orderedLiftedWall Γ B (ρ i) (d i)).val)
    (hInside : ∀ i, range (b i).axis ⊆ U c)
    (hCoarse : CutTree.cutOpen Γ B ⊆ CutTree.cutOpen Γ A)
    (hCut : ∀ z ∈ U c, z ∈ CutTree.cutOpen Γ B ↔ z ∈ CutTree.cutOpen (G c) b)
    {Y : Type*} (read : DownstairsVertex (G c) b ≃ Y) (name : Y → Fin (D).components)
    (hRead : ∀ u w, CutTree.componentRegion Γ B w = U c ∩ CutTree.componentRegion (G c) b u →
      name (read (downstairsComponent (G c) b u)) = N (downstairsComponent Γ B w))
    (T : MulticurveCutData m (pantsDimension g m)) (target : Y ≃ Fin T.components) (hPants : ∀ v, T.genus v = 0)
    (idx : (Q).Boundary c ≃ Fin m)
    (hCusps : ∀ j : {j : Fin n // (Q).cuspVertex j = c},
      pslConjugateOrInverse (P.generator j.val) ((J c) (f (P₀.generator (idx (Sum.inl j))))))
    (hEnds : ∀ e : {e : Fin k × Fin 2 // (Q).edgeVertex e = c},
      ∃ d' : Deck (G c), pslConjugateOrInverse (f (P₀.generator (idx (Sum.inr e)))) d' ∧
        (d' : PSL2) = ((l.equivalence (frame e.val.1 e.val.2) * (B (ι e.val.1)).deck *
          (l.equivalence (frame e.val.1 e.val.2))⁻¹ : Deck Γ) : PSL2))
    (hTargetEnd : ∀ (j : (Q).Boundary c) y,
      name y = original_retained_end_fine_vertex Q c D ι j → target y = T.cuspVertex (idx j))
    (ε : Fin (pantsDimension g m) → Bool) (hTargetSide : ∀ (i : Fin (pantsDimension g m)) (j : Fin 2) y,
      name y = (D).edgeVertex (ρ i,j) → target y = T.edgeVertex (i,if ε i then j.rev else j)) :
    Nonempty ((stockDescriptor a ha).Isomorphism T) := by
  let a₀ := stockTuple a
  let hA := stockSimple a ha
  let X := stockDescriptor a ha
  let hR := originalTransportedDownstairsEquiv R₀.val (G c) a b ha hb f E hE
  let e₀ := (componentEquiv l₀.group a₀ (hA).1 (hA).2.1 (hA).2.2 hF beta₀).symm
  let N₀ := originalNativeCutDownstairsVertexEquiv R₀.val l₀ a
  let v : Fin (X).components ≃ Y := e₀.trans (N₀.trans (hR.trans read))
  let readNative (w : Components l₀.group (orderedCut l₀.group a₀)) := name (read (hR (N₀ w)))
  have hMeet (u : Vertex (G c) b) : (U c ∩ CutTree.componentRegion (G c) b u).Nonempty :=
    original_relative_fine_chamber_meets_coarse_all_ranks Γ A (V c) b hb hInside u
  have hNativeCusp (i : Fin m) :
      e₀ ((X).cuspVertex i) = cuspVertex l₀.group (orderedCut l₀.group a₀) (beta₀ i) :=
    e₀.apply_symm_apply _
  have hNativeSide (i : Fin (pantsDimension g m)) (j : Fin 2) :
      e₀ ((X).edgeVertex (i,j)) = sideVertex l₀.group a₀ (hA).1 (hA).2.1 (hA).2.2 (i,j) :=
    e₀.apply_symm_apply _
  have hStockEnd (j : (Q).Boundary c) :
      name (v ((X).cuspVertex (idx j))) = original_retained_end_fine_vertex Q c D ι j := by
    let p := peripheralPrimitive R₀.val l₀ P₀ (idx j)
    have hp : l₀.equivalence p.val = P₀.generator (idx j) := l₀.equivalence.apply_symm_apply _
    have hParabolic : IsParabolicPSL (l₀.equivalence p.val : PSL2) := by
      rw [hp]
      exact P₀.parabolic (idx j)
    have hCusp : name (v ((X).cuspVertex (idx j))) = readNative
        (cuspVertex l₀.group (orderedCut l₀.group a₀) (Quotient.mk (parabolicCuspSetoid l₀.group) p)) :=
      congrArg readNative (hNativeCusp (idx j))
    refine hCusp.trans ?_
    rcases j with j | j
    · exact original_nested_stock_cusp_incidence R l P κ hi hs hd hf ι R₀ l₀ a ha c b hb f E hE
        hCoarse hCut hMeet (name ∘ read) hRead p hParabolic j.val (by rw [hp]; exact hCusps j)
    · obtain ⟨d',hd',hFrame⟩ := hEnds j
      obtain ⟨⟨i,s⟩,hj⟩ := j
      subst c
      exact original_nested_stock_retained_incidence R l P κ hi hs hd hf ι R₀ l₀ a ha i s b hb f E hE
        hCoarse hCut hMeet (name ∘ read) hRead p hParabolic d' (by rw [hp]; exact hd') hFrame
  obtain ⟨δ,hStockSide⟩ := original_nested_stock_internal_incidence R l P κ hi hs hd hf ι R₀ l₀ a ha c b hb
    f E hE hWord hIncident l_c ρ d hWall hInside hCoarse hCut (name ∘ read) hRead
  refine ⟨original_child_pants_isomorphism_of_native_labels Q c D X T ι ρ idx v name target
    (fun x => (original_native_maximal_fine_cut_is_pants R₀ st P₀ base l₀ a ha x).1) hPants
    hStockEnd hTargetEnd δ ε (fun i j => (congrArg readNative (hNativeSide i j)).trans (hStockSide i j))
    hTargetSide⟩

end WP.V5.GenuineChildCut
