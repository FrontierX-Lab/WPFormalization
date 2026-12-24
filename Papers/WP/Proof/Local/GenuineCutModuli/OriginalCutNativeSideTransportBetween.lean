import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeSidesBetween

/-! Exact correspondence of the raw side-vertex incidences of two actual
cut descriptors under an equivariant original wall-chamber marking. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.FiniteCut (cutLiftSide)

variable (Γ Λ : SurfaceGroup) {m : ℕ} (a : Fin m → PSLAxis Γ) (b : Fin m → PSLAxis Λ)
  (ha : IsSimpleCut Γ a) (hb : IsSimpleCut Λ b)
  (f : Deck Γ ≃* Deck Λ) (hf : ∀ i, (b i).deck = f (a i).deck)
  (E : Vertex Γ a ≃ Vertex Λ b)
  (hE : ∀ (g : Deck Γ) (c : Vertex Γ a), E (componentAction Γ a g c) = componentAction Λ b (f g) (E c))
  (l : SL2Lift (Deck Γ)) (k : SL2Lift (Deck Λ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  [DiscreteTopology k.group] [IsCancelSMul k.group ℍ]
local notation "U" => prescribedNativeTuple Γ l a
local notation "V" => prescribedNativeTuple Λ k b
local notation "hU" => prescribedNativeTuple_simple_disjoint Γ l a ha
local notation "hV" => prescribedNativeTuple_simple_disjoint Λ k b hb
local notation "W" => originalTransportedWallEquiv Γ Λ a b ha hb f hf

/-- Each genuine cuff has one reversal bit accounting simultaneously for
both raw half-sides of its actual original transported wall. -/
theorem originalTransportedNativeVertexEquiv_sideVertex
    (hIncident : ∀ (c : Vertex Γ a) (L : LiftedWall Γ a),
      L.val ⊆ frontier (componentRegion Γ a c) ↔
        ((W) L).val ⊆ frontier (componentRegion Λ b (E c))) :
    ∃ ε : Fin m → Bool, ∀ i j,
      originalTransportedNativeVertexEquiv Γ Λ a b ha hb f E hE l k
        (sideVertex l.group U (hU).1 (hU).2.1 (hU).2.2 (i,j)) =
      sideVertex k.group V (hV).1 (hV).2.1 (hV).2.2 (i,if ε i then j.rev else j) := by
  have hEach (i : Fin m) : ∃ ε : Bool, ∀ j,
      originalTransportedNativeVertexEquiv Γ Λ a b ha hb f E hE l k
        (sideVertex l.group U (hU).1 (hU).2.1 (hU).2.2 (i,j)) =
      sideVertex k.group V (hV).1 (hV).2.1 (hV).2.2 (i,if ε then j.rev else j) := by
    let L := orderedLiftedWall Γ a i 1
    let M := orderedLiftedWall Λ b i (f 1)
    have hM : (W) L = M := originalTransportedWallEquiv_ordered Γ Λ a b ha hb f hf i 1
    obtain ⟨g,hg⟩ := exists_original_native_axisLift_eq_ordered Γ l a i 1
    obtain ⟨d,hd⟩ := exists_original_native_axisLift_eq_ordered Λ k b i (f 1)
    choose c z hz hL hS using fun j : Fin 2 =>
      exists_original_native_chamber_side Γ l a ha i 1 g hg (finTwoEquiv j)
    choose w hw using fun j : Fin 2 => componentRegion_nonempty Λ b (E (c j))
    have hI (j : Fin 2) : M.val ⊆ frontier (componentRegion Λ b (E (c j))) :=
      hM ▸ (hIncident (c j) L).mp (hL j)
    let s (j : Fin 2) := cutLiftSide k.group (w j) (V i) d
    have hCD : c 0 ≠ c 1 := by
      intro h
      obtain ⟨t,_,hT⟩ := native_chamber_side_iff_affine_sign Γ l a ha i 1 g hg
      have h0 := hT (c 0) (z 0) (hz 0)
      have h1 := hT (c 1) (z 1) (hz 1)
      rw [hS 0,h] at h0
      rw [hS 1] at h1
      have hm : (finTwoEquiv (0 : Fin 2) = true ↔ finTwoEquiv (1 : Fin 2) = true) :=
        h0.trans h1.symm
      exact (by decide : ¬ (finTwoEquiv (0 : Fin 2) = true ↔ finTwoEquiv (1 : Fin 2) = true)) hm
    have hDifferent : s 0 ≠ s 1 := by
      intro h
      apply positiveChamber_ne_of_common_wall Λ b hb M (fun eq => hCD (E.injective eq)) (hI 0) (hI 1)
      obtain ⟨t,_,hT⟩ := native_chamber_side_iff_affine_sign Λ k b hb i (f 1) d hd
      have hEquiv := (hT (E (c 0)) (w 0) (hw 0)).symm.trans
        ((show s 0 = true ↔ s 1 = true from by rw [h]).trans
          (hT (E (c 1)) (w 1) (hw 1)))
      by_cases ht : t = -1
      · simpa only [ht,iff_true] using hEquiv
      · simp only [ht,iff_false] at hEquiv
        exact not_iff_not.mp hEquiv
    refine ⟨s 0,fun j => ?_⟩
    have hJ : s j = finTwoEquiv (if s 0 then j.rev else j) := by
      fin_cases j
      · change s 0 = finTwoEquiv (if s 0 then (0 : Fin 2).rev else 0)
        cases s 0 <;> rfl
      · change s 1 = finTwoEquiv (if s 0 then (1 : Fin 2).rev else 1)
        cases h0 : s 0 <;> cases h1 : s 1 <;> first | rfl | exact (hDifferent (h0.trans h1.symm)).elim
    have hOld := original_sideVertex_eq_factoryVertex_of_ordered Γ l a ha i 1 g hg (c j) (z j) (hz j) (hL j) j (hS j)
    have hNew := original_sideVertex_eq_factoryVertex_of_ordered Λ k b hb i (f 1) d hd (E (c j)) (w j) (hw j)
      (hI j) (if s 0 then j.rev else j) hJ
    have hFactory := originalTransportedNativeVertexEquiv_factoryVertex Γ Λ a b ha hb f E hE l k (c j) (z j) (w j) (hz j) (hw j)
    exact (congrArg (originalTransportedNativeVertexEquiv Γ Λ a b ha hb f E hE l k) hOld).trans
      (hFactory.trans hNew.symm)
  exact ⟨fun i => (hEach i).choose,fun i => (hEach i).choose_spec⟩

end WP.V5.Local.CutTree
