import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRetainedCutPeripheralVertex
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeSidesBetween

/-! Both signed shores of an actual inherited fine cuff are compared
at a single common physical wall in the relative and ambient cuts. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Stage1.DisjointCarriers
open WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.FiniteCut (cutLiftSide)

variable (Γ : SurfaceGroup) {r q k : ℕ} (A : Fin r → PSLAxis Γ) (c : Vertex Γ A)

local notation "S" => componentSurface Γ A c
local notation "C" => CutTree.componentRegion Γ A c

/-- A single reversal bit per inherited cuff identifies both actual
relative native half-sides with their ambient native half-sides. -/
theorem original_nested_native_fine_side_transport
    (b : Fin q → PSLAxis (componentSurface Γ A c)) (B : Fin k → PSLAxis Γ)
    (hb : IsSimpleCut S b) (hB : IsSimpleCut Γ B)
    (l : SL2Lift (Deck S)) (m : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
    (ρ : Fin q ↪ Fin k) (d : Fin q → Deck Γ)
    (hWall : ∀ i, (orderedLiftedWall S b i 1).val = (orderedLiftedWall Γ B (ρ i) (d i)).val)
    (hInside : ∀ i, range (b i).axis ⊆ C)
    (hCoarse : CutTree.cutOpen Γ B ⊆ CutTree.cutOpen Γ A)
    (hCut : ∀ z ∈ C, z ∈ CutTree.cutOpen Γ B ↔ z ∈ CutTree.cutOpen S b)
    (e : DownstairsVertex S b → DownstairsVertex Γ B)
    (hRead : ∀ (u : Vertex S b) (w : Vertex Γ B),
      CutTree.componentRegion Γ B w = C ∩ CutTree.componentRegion S b u →
        e (downstairsComponent S b u) = downstairsComponent Γ B w) :
    let f := prescribedNativeTuple S l b
    let g := prescribedNativeTuple Γ m B
    let hf := prescribedNativeTuple_simple_disjoint S l b hb
    let hg := prescribedNativeTuple_simple_disjoint Γ m B hB
    let N := originalNativeCutDownstairsVertexEquiv S l b
    let M := originalNativeCutDownstairsVertexEquiv Γ m B
    ∃ ε : Fin q → Bool, ∀ (i : Fin q) (j : Fin 2),
      e (N (sideVertex l.group f (hf).1 (hf).2.1 (hf).2.2 (i,j))) =
        M (sideVertex m.group g (hg).1 (hg).2.1 (hg).2.2 (ρ i,if ε i then j.rev else j)) := by
  intro f g hf hg N M
  classical
  obtain ⟨E,hE⟩ := exists_original_nested_fine_vertex_equiv Γ A c b B hCoarse hCut
  have hMeet (u : Vertex S b) : (C ∩ CutTree.componentRegion S b u).Nonempty :=
    original_relative_fine_chamber_meets_coarse_all_ranks Γ A c b hb hInside u
  have hEach (i : Fin q) : ∃ ε : Bool, ∀ j : Fin 2,
      e (N (sideVertex l.group f (hf).1 (hf).2.1 (hf).2.2 (i,j))) =
        M (sideVertex m.group g (hg).1 (hg).2.1 (hg).2.2 (ρ i,if ε then j.rev else j)) := by
    let L := orderedLiftedWall S b i 1
    let K := orderedLiftedWall Γ B (ρ i) (d i)
    have hLIn : L.val ⊆ C := by
      rintro _ ⟨x,hx,rfl⟩
      simpa only [Subgroup.coe_one,one_smul] using hInside i hx
    obtain ⟨a,ha⟩ := exists_original_native_axisLift_eq_ordered S l b i 1
    obtain ⟨t,ht⟩ := exists_original_native_axisLift_eq_ordered Γ m B (ρ i) (d i)
    choose u z hz hL hSide using fun j : Fin 2 =>
      exists_original_native_chamber_side S l b hb i 1 a ha (finTwoEquiv j)
    let W (j : Fin 2) := E ⟨u j,hMeet (u j)⟩
    have hR (j : Fin 2) : CutTree.componentRegion Γ B (W j).val = C ∩ CutTree.componentRegion S b (u j) :=
      (hE ⟨u j,hMeet (u j)⟩).1
    choose y hy using fun j : Fin 2 => componentRegion_nonempty Γ B (W j).val
    have hK (j : Fin 2) : K.val ⊆ frontier (CutTree.componentRegion Γ B (W j).val) :=
      original_nested_fine_wall_incident A c b B (u j) (W j).val (hR j) L K (hL j) hLIn (hWall i)
    have hUV : u 0 ≠ u 1 := by
      intro h
      obtain ⟨s,_,hT⟩ := native_chamber_side_iff_affine_sign S l b hb i 1 a ha
      have h0 := hT (u 0) (z 0) (hz 0)
      have h1 := hT (u 1) (z 1) (hz 1)
      rw [hSide 0,h] at h0
      rw [hSide 1] at h1
      exact (by decide : ¬ (finTwoEquiv (0 : Fin 2) = true ↔ finTwoEquiv (1 : Fin 2) = true))
        (h0.trans h1.symm)
    let s (j : Fin 2) := cutLiftSide m.group (y j) (g (ρ i)) t
    have hsNe : s 0 ≠ s 1 := by
      intro h
      have hNe : (W 0).val ≠ (W 1).val := fun hw =>
        hUV (congrArg Subtype.val (E.injective (Subtype.ext hw)))
      apply positiveChamber_ne_of_common_wall Γ B hB K hNe (hK 0) (hK 1)
      obtain ⟨v,_,hT⟩ := native_chamber_side_iff_affine_sign Γ m B hB (ρ i) (d i) t ht
      have hEquiv := (hT (W 0).val (y 0) (hy 0)).symm.trans
        ((show s 0 = true ↔ s 1 = true from by rw [h]).trans (hT (W 1).val (y 1) (hy 1)))
      by_cases hv : v = -1
      · simpa only [hv,iff_true] using hEquiv
      · simp only [hv,iff_false] at hEquiv
        exact not_iff_not.mp hEquiv
    refine ⟨s 0,fun j => ?_⟩
    have hJ : s j = finTwoEquiv (if s 0 then j.rev else j) := by
      fin_cases j
      · change s 0 = finTwoEquiv (if s 0 then (0 : Fin 2).rev else 0)
        cases s 0 <;> rfl
      · change s 1 = finTwoEquiv (if s 0 then (1 : Fin 2).rev else 1)
        cases h0 : s 0 <;> cases h1 : s 1 <;> first | rfl | exact (hsNe (h0.trans h1.symm)).elim
    have hLocal := original_sideVertex_eq_factoryVertex_of_ordered S l b hb i 1 a ha
      (u j) (z j) (hz j) (hL j) j (hSide j)
    have hAmbient := original_sideVertex_eq_factoryVertex_of_ordered Γ m B hB (ρ i) (d i) t ht
      (W j).val (y j) (hy j) (hK j) (if s 0 then j.rev else j) hJ
    have hLocalVertex := originalNativeCutDownstairsVertexEquiv_factoryVertex S l b (u j) (z j) (hz j)
    have hAmbientVertex := originalNativeCutDownstairsVertexEquiv_factoryVertex Γ m B (W j).val (y j) (hy j)
    exact (congrArg e ((congrArg N hLocal).trans hLocalVertex)).trans
      ((hRead (u j) (W j).val (hR j)).trans ((congrArg M hAmbient).trans hAmbientVertex).symm)
  exact ⟨fun i => (hEach i).choose,fun i => (hEach i).choose_spec⟩

end WP.V5.GenuineChildCut
