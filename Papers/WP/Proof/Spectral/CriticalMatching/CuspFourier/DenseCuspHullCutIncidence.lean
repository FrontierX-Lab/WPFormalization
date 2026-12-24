import Papers.WP.Proof.Geometry.ActualCutCoarsenedSides

/-! A genuine visible waist of a closed regular cut region has exactly
one incident signed side in that region. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory MarkedCut

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Recover the genuine one-sided incidences of a regular projected
hull from its actual closed region and exact visible cut frontier.
Erasing one waist is used on the original cut chambers themselves. -/
theorem original_regular_cut_piece_side_unique
    {r : ℕ} (κ : Fin r → Classes.Primitive Γ) (hi : Function.Injective κ)
    (hs : ∀ e, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ (κ e)).axis)
      (Ico 0 (Classes.length Γ (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Γ (κ i)) (Classes.trace Γ (κ j)))
    (v : Components Γ (orderedCut Γ κ))
    (Y : Set (OrbitSurface Γ)) (hInterior : interior Y = componentImage Γ (orderedCut Γ κ) v)
    (hClosure : closure (interior Y) = Y) (hFront : frontier Y = cutTrace Γ (orderedCut Γ κ)) :
    ∀ i, ∃! b : Fin 2, sideVertex Γ κ hi hs hd (i, b) = v := by
  classical
  let F := orderedCut Γ κ
  let C := componentImage Γ F v
  have hClosed : IsClosed Y := hClosure ▸ isClosed_closure
  have hCI : interior Y = C := hInterior
  have hCClosure : closure C = Y := (congrArg closure hCI).symm.trans hClosure
  have hCOpen : IsOpen C := componentImage_open Γ F v
  have hCFront : frontier C = frontier Y := by
    rw [hCOpen.frontier_eq, hCClosure, ← hCI, frontier, hClosed.closure_eq]
  intro i
  let p := OrbitSurface.projection Γ ((Classes.representative Γ (κ i)).axis 0)
  have hp : p ∈ Classes.trace Γ (κ i) := mem_image_of_mem _ (mem_range_self 0)
  have hκ : κ i ∈ F := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hpCut : p ∈ cutTrace Γ F := ⟨κ i, hκ, hp⟩
  have hpF : p ∈ frontier Y := hFront.symm ▸ hpCut
  have hpC : p ∈ frontier C := hCFront.symm ▸ hpF
  obtain ⟨a, ha, hap⟩ := mem_frontier_componentImage_exists_side_vertex Γ κ hi hs hd v hpC
  have hai : a.1 = i := by
    by_contra h
    exact Set.disjoint_left.mp (hd a.1 i h) hap hp
  have hExist : sideVertex Γ κ hi hs hd (i, a.2) = v := by
    rcases a with ⟨a, b⟩
    change a = i at hai
    subst a
    exact ha
  refine ⟨a.2, hExist, ?_⟩
  intro b hb
  by_contra hDiff
  have hSides (j : Fin 2) : sideVertex Γ κ hi hs hd (i, j) = v := by
    have hCases : j = b ∨ j = a.2 := by
      by_contra! h
      have h1 : j.val ≠ b.val := fun he => h.1 (Fin.ext he)
      have h2 : j.val ≠ a.2.val := fun he => h.2 (Fin.ext he)
      have h3 : b.val ≠ a.2.val := fun he => hDiff (Fin.ext he)
      omega
    rcases hCases with rfl | rfl
    · exact hb
    · exact hExist
  let E := F.erase (κ i)
  let hEF : E ⊆ F := Finset.erase_subset _ _
  let q := nativeCoarsenVertex Γ F E hEF
  let W := componentImage Γ E (q v)
  have hFibre (w : Components Γ F) (he : q w = q v) : w = v := by
    rcases (native_coarsen_erase_eq_iff Γ κ hi hs hd i w v).mp he with h | ⟨⟨j, hj⟩, _⟩
    · exact h
    · exact hj.symm.trans (hSides j)
  have hpE : p ∈ complement Γ E := by
    rintro ⟨c, hc, hpc⟩
    have hc' := (Finset.mem_erase.mp hc)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc'.2
    have hij : i ≠ j := fun he => hc'.1 (congrArg κ he.symm)
    exact Set.disjoint_left.mp (hd i j hij) hp hpc
  have hpW : p ∈ W :=
    mem_coarse_chamber_of_closure Γ F E hEF v (frontier_subset_closure hpC) hpE
  have hWY : W ⊆ Y := by
    intro x hx
    by_cases hxF : x ∈ complement Γ F
    · let w := ConnectedComponents.mk (⟨x, hxF⟩ : complement Γ F)
      have hxc : x ∈ componentImage Γ F w := (componentImage_iff Γ F w ⟨x, hxF⟩).mpr rfl
      have hxw := native_coarse_chamber_contains_fine Γ F E hEF w hxc
      have he : q w = q v := by
        by_contra hn
        exact Set.disjoint_left.mp (componentImages_disjoint Γ E hn) hxw hx
      have hxc' : x ∈ C := by
        change x ∈ componentImage Γ F v
        rw [← hFibre w he]
        exact hxc
      exact hCClosure ▸ subset_closure hxc'
    · have hxCut : x ∈ cutTrace Γ F := not_not.mp hxF
      exact hClosed.frontier_subset (hFront.symm ▸ hxCut)
  exact hpF.2 (interior_maximal hWY (componentImage_open Γ E (q v)) hpW)

end WP.V5.Stage1.DenseCuspZero
