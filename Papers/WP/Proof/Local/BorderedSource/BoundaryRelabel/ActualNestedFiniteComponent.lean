import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualNestedSingletonComponent
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallSides

/-! Every inherited fine component is the actual coarse chamber
intersected with the corresponding whole-plane child component.
The identified groups are the original literal deck subgroups. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 750000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen
open WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding

variable (Γ : SurfaceGroup) {m q : ℕ} (A : Fin m → PSLAxis Γ) (c : CutTree.Vertex Γ A)

local notation "S" => componentSurface Γ A c
local notation "C" => CutTree.componentRegion Γ A c

private theorem cutOpen_iff_original_singletons (G : SurfaceGroup) {q : ℕ}
    (B : Fin q → PSLAxis G) (z : ℍ) :
    z ∈ CutTree.cutOpen G B ↔ ∀ i, z ∈ CutTree.cutOpen G (fun _ : Fin 1 => B i) := by
  change projection G z ∉ downstairsCut G B ↔
    ∀ i, projection G z ∉ downstairsCut G (fun _ : Fin 1 => B i)
  simp only [downstairsCut,mem_iUnion]
  constructor
  · intro h i hi
    exact h ⟨i,hi.choose_spec⟩
  · intro h hex
    obtain ⟨i,hi⟩ := hex
    exact h i ⟨0,hi⟩

private theorem deck_preserves_original_coarse_chamber (d : Deck S) :
    (fun x : ℍ => (d : PSL2) • x) '' C = C := by
  obtain ⟨g,hg,he⟩ := Subgroup.mem_map.mp d.property
  change (g : PSL2) = (d : PSL2) at he
  have h := (mem_componentStabilizer_iff_region Γ A c g).mp hg
  rwa [he] at h

private theorem lifted_relative_wall_inside (G : SurfaceGroup) {k : ℕ}
    (B : Fin k → PSLAxis G) (U : Set ℍ)
    (hU : ∀ d : Deck G, (fun x : ℍ => (d : PSL2) • x) '' U = U)
    (hInside : ∀ i, range (B i).axis ⊆ U) (W : LiftedWall G B) : W.val ⊆ U := by
  obtain ⟨i,d,hd⟩ := W.property
  rw [hd,←hU d]
  exact image_mono (hInside i)

private theorem frontier_mem_relative_cutOpen_of_invariant (G : SurfaceGroup) {k : ℕ}
    (B : Fin k → PSLAxis G) (U : Set ℍ) (hOpen : IsOpen U)
    (hU : ∀ d : Deck G, (fun x : ℍ => (d : PSL2) • x) '' U = U)
    (hInside : ∀ i, range (B i).axis ⊆ U) : frontier U ⊆ CutTree.cutOpen G B := by
  intro z hz
  have hOutside : z ∉ U := by
    rw [frontier,hOpen.interior_eq] at hz
    exact hz.2
  by_contra h
  rw [CutTree.cutOpen,mem_compl_iff,not_not,preimage_downstairsCut_eq_liftedWalls,mem_iUnion] at h
  obtain ⟨W,hW⟩ := h
  exact hOutside (lifted_relative_wall_inside G B U hU hInside W hW)

/-- All lifted relative cut walls stay inside the original coarse chamber.
Its retained boundary geodesics stay in the open relative complement. -/
theorem original_coarse_frontier_mem_relative_cutOpen
    (b : Fin q → PSLAxis (componentSurface Γ A c))
    (hInside : ∀ i, range (b i).axis ⊆ C) : frontier C ⊆ CutTree.cutOpen S b :=
  frontier_mem_relative_cutOpen_of_invariant S b C (componentRegion_isOpen Γ A c)
    (deck_preserves_original_coarse_chamber Γ A c) hInside

/-- Extra fine cuts in other original chambers do not remove points from
this coarse chamber. The local complement therefore contains exactly the
retained relative cuts, even in the full parent refinement. -/
theorem original_nested_full_fine_cutOpen_iff
    (b : Fin q → PSLAxis (componentSurface Γ A c)) (p : Fin q → PSLAxis Γ)
    {k : ℕ} (B : Fin k → PSLAxis Γ)
    (hAxis : ∀ i, range (b i).axis = range (p i).axis)
    (hInside : ∀ i, range (p i).axis ⊆ C)
    (hCoarse : ∀ i : Fin m, ∃ j : Fin k,
      CutTree.cutOpen Γ (fun _ : Fin 1 => B j) = CutTree.cutOpen Γ (fun _ : Fin 1 => A i))
    (hRelative : ∀ i : Fin q, ∃ j : Fin k,
      CutTree.cutOpen Γ (fun _ : Fin 1 => B j) = CutTree.cutOpen Γ (fun _ : Fin 1 => p i))
    (hOther : ∀ j : Fin k,
      (∃ i : Fin q, CutTree.cutOpen Γ (fun _ : Fin 1 => B j) = CutTree.cutOpen Γ (fun _ : Fin 1 => p i)) ∨
      C ⊆ CutTree.cutOpen Γ (fun _ : Fin 1 => B j)) :
    CutTree.cutOpen Γ B ⊆ CutTree.cutOpen Γ A ∧
      ∀ z ∈ C, z ∈ CutTree.cutOpen Γ B ↔ z ∈ CutTree.cutOpen S b := by
  constructor
  · intro z hz
    apply (cutOpen_iff_original_singletons Γ A z).mpr
    intro i
    obtain ⟨j,hj⟩ := hCoarse i
    rw [←hj]
    exact (cutOpen_iff_original_singletons Γ B z).mp hz j
  · intro z hz
    rw [cutOpen_iff_original_singletons Γ B,cutOpen_iff_original_singletons S b]
    constructor
    · intro h i
      obtain ⟨j,hj⟩ := hRelative i
      apply (original_nested_singleton_cutOpen_iff Γ A c (b i) (p i) (hAxis i) (hInside i) z hz).mp
      rw [←hj]
      exact h j
    · intro h j
      rcases hOther j with ⟨i,hi⟩ | hSkip
      · rw [hi]
        exact (original_nested_singleton_cutOpen_iff Γ A c (b i) (p i) (hAxis i) (hInside i) z hz).mpr (h i)
      · exact hSkip hz

private theorem fine_chamber_meets_invariant_open (G : SurfaceGroup) {k : ℕ}
    (B : Fin k → PSLAxis G) (hB : IsSimpleCut G B) (U : Set ℍ)
    (hOpen : IsOpen U) (hU : ∀ d : Deck G, (fun x : ℍ => (d : PSL2) • x) '' U = U)
    (hNe : U.Nonempty) (hInside : ∀ i, range (B i).axis ⊆ U)
    (v : CutTree.Vertex G B) : (U ∩ CutTree.componentRegion G B v).Nonempty := by
  by_cases h : k = 0
  · subst k
    have hc : CutTree.cutOpen G B = univ := by
      ext z
      simp only [CutTree.cutOpen,downstairsCut,mem_compl_iff,mem_preimage,mem_iUnion,mem_univ,iff_true]
      rintro ⟨i,_⟩
      exact i.elim0
    obtain ⟨z,hz⟩ := componentRegion_nonempty G B v
    have hAll : CutTree.componentRegion G B v = univ := by
      rw [componentRegion_eq_componentIn G B v ⟨z,hz.1⟩ hz.2]
      change connectedComponentIn (CutTree.cutOpen G B) z = univ
      rw [hc,connectedComponentIn_univ]
      exact PreconnectedSpace.connectedComponent_eq_univ z
    rw [hAll,inter_univ]
    exact hNe
  · obtain ⟨W,hW⟩ := exists_incident_lifted_wall G B hB ⟨0,Nat.pos_of_ne_zero h⟩ v
    obtain ⟨i,d,hEq⟩ := W.property
    let z := (d : PSL2) • (B i).axis 0
    have hzW : z ∈ W.val := hEq.symm ▸ mem_image_of_mem _ (mem_range_self 0)
    have hzU := lifted_relative_wall_inside G B U hU hInside W hzW
    exact mem_closure_iff.mp (frontier_subset_closure (hW hzW)) U hOpen hzU

/-- Every whole-plane child chamber meets the original coarse chamber,
including a child with no internal pants slots. -/
theorem original_relative_fine_chamber_meets_coarse_all_ranks
    (b : Fin q → PSLAxis (componentSurface Γ A c))
    (hS : IsSimpleCut S b) (hInside : ∀ i, range (b i).axis ⊆ C)
    (u : @CutTree.Vertex S q b) : (C ∩ @CutTree.componentRegion S q b u).Nonempty :=
  fine_chamber_meets_invariant_open S b hS C (componentRegion_isOpen Γ A c)
    (deck_preserves_original_coarse_chamber Γ A c) (componentRegion_nonempty Γ A c) hInside u

end WP.V5.BoundaryRelabelProposal
