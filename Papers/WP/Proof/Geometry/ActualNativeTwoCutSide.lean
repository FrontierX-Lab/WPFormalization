import Papers.WP.Proof.Geometry.ActualNativeTwoCutPath
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGenus
import Papers.WP.Proof.Combinatorics.CarrierCut.Counts

/-! The preimage of a real singleton chamber under the native coarsening
map is its actual deleted-edge side in a two-waist cut. Original cusp
labels stay on that side. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open WP.External PrimitiveAxisBridge GlobalFactory WP.Geometry.HyperbolicCusps
open WP.RandomGeometry.PlanarCut WP.V5.Stage1.TreeSides

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (κ : Fin 2 → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "edge" => sideVertex Δ κ hi hs hd
local notation "K" i:max => κ ∘ keepOnlyIndex i
local notation "E" i:max => orderedCut Δ (K i)
local notation "KI" i:max => hi.comp (keepOnlyIndex i).injective
local notation "KS" i:max => (fun e : Fin 1 => hs (keepOnlyIndex i e))
local notation "KD" i:max => (fun (a b : Fin 1) h => hd (keepOnlyIndex i a) (keepOnlyIndex i b)
  ((keepOnlyIndex i).injective.ne h))
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "D₁" i:max => cutData Δ (K i) (KI i) (KS i) (KD i) hf β
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "α₁" i:max => componentEquiv Δ (K i) (KI i) (KS i) (KD i) hf β

/-- The exact parent cut label for each original fine chamber. -/
def nativeTwoCutParentLabel (i : Fin 2) (v : Fin (D).components) : Fin (D₁ i).components :=
  (α₁ i) (nativeTwoCutParent Δ κ i ((α).symm v))

local notation "p" i:max => nativeTwoCutParentLabel Δ κ hi hs hd hf β i

@[simp] theorem nativeTwoCutParentLabel_side (i : Fin 2) (b : Fin 2) :
    (p i) ((D).edgeVertex (i,b)) = (D₁ i).edgeVertex (0,b) := by
  change (α₁ i) (nativeTwoCutParent Δ κ i ((α).symm ((α) (edge (i,b))))) =
    (D₁ i).edgeVertex (0,b)
  rw [Equiv.symm_apply_apply]
  exact nativeTwoCutParent_side Δ κ hi hs hd hf β i b

@[simp] theorem nativeTwoCutParentLabel_cusp (i : Fin 2) (j : Fin n) :
    (p i) ((D).cuspVertex j) = (D₁ i).cuspVertex j := by
  change (α₁ i) (nativeTwoCutParent Δ κ i ((α).symm
    ((α) (GlobalFactory.cuspVertex Δ F (β j))))) = (D₁ i).cuspVertex j
  rw [Equiv.symm_apply_apply]
  exact nativeTwoCutParent_cusp Δ κ hi hs hd hf β i j

theorem nativeTwoCutParentLabel_eq_iff (i : Fin 2) (v w : Fin (D).components) :
    (p i) v = (p i) w ↔ v = w ∨
      (∃ b : Fin 2, (D).edgeVertex (i.rev,b) = v) ∧ (∃ b : Fin 2, (D).edgeVertex (i.rev,b) = w) := by
  unfold nativeTwoCutParentLabel
  rw [(α₁ i).injective.eq_iff,nativeTwoCutParent_eq_iff Δ κ hi hs hd]
  constructor
  · intro h
    rcases h with h | ⟨⟨b,hb⟩,⟨b',hb'⟩⟩
    · exact Or.inl ((α).symm.injective h)
    · exact Or.inr ⟨⟨b,(α).eq_symm_apply.mp hb⟩,⟨b',(α).eq_symm_apply.mp hb'⟩⟩
  · intro h
    rcases h with rfl | ⟨⟨b,hb⟩,⟨b',hb'⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨b,(α).eq_symm_apply.mpr hb⟩,⟨b',(α).eq_symm_apply.mpr hb'⟩⟩

/-- The true fine vertices on one physical side of the retained waist. -/
def nativeTwoCutSide (i : Fin 2) (b : Fin 2) : Finset (Fin (D).components) :=
  Finset.univ.filter (fun v => (p i) v = (D₁ i).edgeVertex (0,b))

local notation "U" i:max b:max => nativeTwoCutSide Δ κ hi hs hd hf β i b

@[simp] theorem mem_nativeTwoCutSide (i b : Fin 2) (v : Fin (D).components) :
    v ∈ U i b ↔ (p i) v = (D₁ i).edgeVertex (0,b) := by
  simp only [nativeTwoCutSide,Finset.mem_filter,Finset.mem_univ,true_and]

/-- The true coarse chamber gives exactly the deleted-edge connected side
of the actual two-piece interface. -/
theorem nativeTwoCutSide_eq_deleted
    (hSep : ∀ i : Fin 2, (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1))
    (i b : Fin 2) :
    U i b = deletedComponent (D) i ((D).edgeVertex (i,b)) := by
  have hConn := cut_connected Δ κ hi hs hd hf β
  have h3 := (native_two_separating_waists_three_components Δ κ hi hs hd hf β hSep).1
  have hPair : edgePair (D) i.rev ≠ edgePair (D) i := by
    intro h
    have hMerge : (p i) ((D).edgeVertex (i.rev,0)) = (p i) ((D).edgeVertex (i.rev,1)) :=
      (nativeTwoCutParentLabel_eq_iff Δ κ hi hs hd hf β i _ _).mpr
        (Or.inr ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩)
    have hSeparate : (p i) ((D).edgeVertex (i,0)) ≠ (p i) ((D).edgeVertex (i,1)) := by
      simpa only [nativeTwoCutParentLabel_side] using hSep i
    rcases Sym2.eq_iff.mp h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact hSeparate (h₀ ▸ h₁ ▸ hMerge)
    · exact hSeparate (h₀ ▸ h₁ ▸ hMerge.symm)
  have hAdj : ((graph (D)).deleteEdges {edgePair (D) i}).Adj
      ((D).edgeVertex (i.rev,0)) ((D).edgeVertex (i.rev,1)) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨original_edge_adj (D) hConn h3 i.rev,?_⟩
    exact hPair
  ext v
  rw [mem_nativeTwoCutSide,←nativeTwoCutParentLabel_side Δ κ hi hs hd hf β i b,
    mem_deletedComponent]
  constructor
  · intro h
    rcases (nativeTwoCutParentLabel_eq_iff Δ κ hi hs hd hf β i v ((D).edgeVertex (i,b))).mp h with
      rfl | ⟨⟨a,ha⟩,⟨z,hz⟩⟩
    · exact .rfl
    · rw [←ha,←hz]
      fin_cases a <;> fin_cases z
      · exact .rfl
      · exact hAdj.symm.reachable
      · exact hAdj.reachable
      · exact .rfl
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail path hadj hp =>
      obtain ⟨hAdj,hNe⟩ := SimpleGraph.deleteEdges_adj.mp hadj
      obtain ⟨_,e,hEdge⟩ := hAdj
      have he : e = i.rev := by
        by_contra he
        have heq : e = i := by fin_cases i <;> fin_cases e <;> first | rfl | exact (he rfl).elim
        subst e
        apply hNe
        rcases hEdge with ⟨h0,h1⟩ | ⟨h0,h1⟩
        · exact mem_singleton_iff.mpr (by rw [←h0,←h1]; rfl)
        · exact mem_singleton_iff.mpr (by rw [←h0,←h1]; exact Sym2.eq_swap)
      rw [he] at hEdge
      refine ((nativeTwoCutParentLabel_eq_iff Δ κ hi hs hd hf β i _ _).mpr (Or.inr ?_)).trans hp
      rcases hEdge with ⟨h0,h1⟩ | ⟨h0,h1⟩
      · exact ⟨⟨1,h1⟩,⟨0,h0⟩⟩
      · exact ⟨⟨0,h1⟩,⟨1,h0⟩⟩

theorem nativeTwoCutSide_isSide
    (hSep : ∀ i : Fin 2, (D₁ i).edgeVertex (0,0) ≠ (D₁ i).edgeVertex (0,1))
    (i b : Fin 2) : (D).IsSide i (U i b) := by
  have hConn := cut_connected Δ κ hi hs hd hf β
  have h3 := (native_two_separating_waists_three_components Δ κ hi hs hd hf β hSep).1
  rw [nativeTwoCutSide_eq_deleted Δ κ hi hs hd hf β hSep]
  fin_cases b
  · exact original_edge_side (D) hConn h3 i
  · change (D).IsSide i (deletedComponent D i ((D).edgeVertex (i,1)))
    rw [←deletedComponent_complement (D) hConn i (original_edge_bridge (D) hConn h3 i)]
    exact side_complement (D) i _ (original_edge_side (D) hConn h3 i)

theorem nativeTwoCutSide_cuspSet (i b : Fin 2) :
    (D).cuspSet (U i b) = (D₁ i).cuspSet {(D₁ i).edgeVertex (0,b)} := by
  ext j
  simp only [MulticurveCutData.cuspSet,Finset.mem_filter,Finset.mem_univ,true_and,mem_nativeTwoCutSide,
    nativeTwoCutParentLabel_cusp,Finset.mem_singleton]

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
