import Papers.WP.Proof.Geometry.ActualCutCoarsenedSides
import Papers.WP.Proof.Geometry.ActualOrderedCutCuspTransport
import Papers.WP.Proof.Combinatorics.TreeSides.CutSides
import Papers.WP.Proof.Topology.ActualMarkedCutGraphConnected

/-! The joint native cut of two capped separating waists is a physical
three-piece path. Its actual coarse cuts are obtained by deleting each
one of the two geodesics. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open WP.External PrimitiveAxisBridge GlobalFactory WP.Geometry.HyperbolicCusps
open WP.RandomGeometry.PlanarCut

/-- The ordered singleton based on an original index. -/
def keepOnlyIndex {r : ℕ} (i : Fin r) : Fin 1 ↪ Fin r :=
  ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (κ : Fin 2 → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))

local notation "F" => orderedCut Δ κ
local notation "edge" => sideVertex Δ κ hi hs hd
local notation "K" i:max => κ ∘ keepOnlyIndex i
local notation "E" i:max => orderedCut Δ (K i)
local notation "KI" i:max => hi.comp (keepOnlyIndex i).injective
local notation "KS" i:max => (fun e : Fin 1 => hs (keepOnlyIndex i e))
local notation "KD" i:max => (fun (a b : Fin 1) h => hd (keepOnlyIndex i a) (keepOnlyIndex i b)
  ((keepOnlyIndex i).injective.ne h))

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
include hi in
private theorem orderedCut_keepOnly_eq_erase (i : Fin 2) :
    E i = (F).erase (κ i.rev) := by
  have hne : i ≠ i.rev := by fin_cases i <;> decide
  have hIndex (j : Fin 2) (h : j ≠ i.rev) : j = i := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  ext c
  constructor
  · intro h
    have hc : κ i = c := by
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hj
    rw [←hc]
    exact Finset.mem_erase.mpr ⟨hi.ne hne,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  · intro h
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    have hj := hIndex j (fun he => hn (congrArg κ he))
    rw [hj]
    exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem orderedCut_keepOnly_subset (i : Fin 2) : E i ⊆ F := by
  intro c hc
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- Parent chamber for the actual physical complement of just the
designated waist. -/
def nativeTwoCutParent (i : Fin 2) :
    Components Δ F → Components Δ (E i) :=
  nativeCoarsenVertex Δ F (E i) (orderedCut_keepOnly_subset Δ κ i)

theorem nativeTwoCutParent_eq_iff (i : Fin 2) (v w : Components Δ F) :
    nativeTwoCutParent Δ κ i v = nativeTwoCutParent Δ κ i w ↔
      v = w ∨ (∃ b : Fin 2, edge (i.rev,b) = v) ∧ (∃ b : Fin 2, edge (i.rev,b) = w) := by
  unfold nativeTwoCutParent
  have h := native_coarsen_erase_eq_iff Δ κ hi hs hd i.rev v w
  dsimp only at h
  have hAux (E₀ : Finset (Classes.Primitive Δ)) (he : E₀ = (F).erase (κ i.rev))
      (hle : E₀ ⊆ F) :
      nativeCoarsenVertex Δ F E₀ hle v = nativeCoarsenVertex Δ F E₀ hle w ↔
        v = w ∨ (∃ b : Fin 2, edge (i.rev,b) = v) ∧ (∃ b : Fin 2, edge (i.rev,b) = w) := by
    subst E₀
    exact h
  exact hAux _ (orderedCut_keepOnly_eq_erase Δ κ hi i) _

variable (hf : OrbitSurface.area Δ univ ≠ ⊤) {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "D₁" i:max => cutData Δ (K i) (KI i) (KS i) (KD i) hf β
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "α₁" i:max => componentEquiv Δ (K i) (KI i) (KS i) (KD i) hf β

theorem nativeTwoCutParent_side (i : Fin 2) (b : Fin 2) :
    (α₁ i) (nativeTwoCutParent Δ κ i (edge (i,b))) = (D₁ i).edgeVertex (0,b) := by
  have h := native_ordered_cut_retained_half_side_transport Δ κ hi hs hd hf β (keepOnlyIndex i) 0 b
  dsimp only at h
  change (α₁ i) (nativeTwoCutParent Δ κ i ((α).symm ((α) (edge (i,b))))) =
    (D₁ i).edgeVertex (0,b) at h
  simpa only [Equiv.symm_apply_apply] using h

theorem nativeTwoCutParent_cusp (i : Fin 2) (j : Fin n) :
    (α₁ i) (nativeTwoCutParent Δ κ i (GlobalFactory.cuspVertex Δ F (β j))) = (D₁ i).cuspVertex j := by
  have h := native_ordered_cut_cusp_vertex_transport Δ κ hi hs hd hf β (keepOnlyIndex i) j
  dsimp only at h
  change (α₁ i) (nativeTwoCutParent Δ κ i ((α).symm
    ((α) (GlobalFactory.cuspVertex Δ F (β j))))) = (D₁ i).cuspVertex j at h
  simpa only [Equiv.symm_apply_apply] using h

theorem nativeTwoCutParent_surjective (i : Fin 2) :
    Function.Surjective (nativeTwoCutParent Δ κ i) :=
  native_coarsen_vertex_surjective Δ F (E i) (orderedCut_keepOnly_subset Δ κ i)

include hs hd hf in
theorem nativeTwoCutParent_area (i : Fin 2) (v : Components Δ (E i)) :
    OrbitSurface.area Δ (componentImage Δ (E i) v) =
      ∑' a : {a : Components Δ F // nativeTwoCutParent Δ κ i a = v},
        OrbitSurface.area Δ (componentImage Δ F a.val) := by
  let _ : Finite (Components Δ F) :=
    finite_components Δ F hf (orderedCut_simple Δ κ hs) (orderedCut_disjoint Δ κ hd)
  exact native_coarse_chamber_area_eq_tsum Δ F (E i) (orderedCut_keepOnly_subset Δ κ i) v

/-- The exact two-waist cut is a three-piece tree if both actual
single-waist cuts separate. In particular there is a genuine two-sided
cut graph on the same physical components for each original waist. -/
theorem native_two_separating_waists_three_components
    (hSep : ∀ i : Fin 2, (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1)) :
    (D).components = 3 ∧ ∀ i : Fin 2, ∃ U, (D).IsSide i U := by
  have hTwo (i : Fin 2) :
      nativeTwoCutParent Δ κ i (edge (i,0)) ≠ nativeTwoCutParent Δ κ i (edge (i,1)) := by
    intro h
    apply hSep i
    rw [←nativeTwoCutParent_side Δ κ hi hs hd hf β i 0,
      ←nativeTwoCutParent_side Δ κ hi hs hd hf β i 1,h]
  have h01 : edge (1,0) ≠ edge (1,1) := fun h => hTwo 1 (congrArg (nativeTwoCutParent Δ κ 1) h)
  let p := nativeTwoCutParent Δ κ 0
  let a := edge (1,0)
  let b := edge (1,1)
  have hAB : p a = p b :=
    (nativeTwoCutParent_eq_iff Δ κ hi hs hd 0 a b).mpr
      (Or.inr ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩)
  obtain ⟨c,hCA⟩ : ∃ c, p c ≠ p a := by
    by_cases h : p (edge (0,0)) = p a
    · exact ⟨edge (0,1),fun he => hTwo 0 (h.trans he.symm)⟩
    · exact ⟨edge (0,0),h⟩
  have hca : c ≠ a := fun he => hCA (congrArg p he)
  have hcb : c ≠ b := fun he => hCA ((congrArg p he).trans hAB.symm)
  let f : Fin 3 → Fin (D).components := ![(α) a,(α) b,(α) c]
  have hInj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact False.elim (by
      have he := (α).injective h
      first
      | exact h01 he
      | exact h01 he.symm
      | exact hca he
      | exact hca he.symm
      | exact hcb he
      | exact hcb he.symm)
  have hLower : 3 ≤ (D).components := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hInj
  have hConn := cut_connected Δ κ hi hs hd hf β
  have hUpper := WP.V5.Stage1.CarrierCut.connected_components_le (D) hConn
  have h3 : (D).components = 3 := by omega
  exact ⟨h3,fun i => ⟨_,WP.V5.Stage1.TreeSides.original_edge_side (D) hConn h3 i⟩⟩

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
