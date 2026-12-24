import Papers.WP.Proof.Geometry.ActualCoarseChamberArea

/-! A removed physical cuff merges its two actual incident sides.
The argument uses their common ambient frontier and the openness of
the coarse chambers on the same quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

open PrimitiveAxisBridge

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- A point of the closure of a real fine chamber lies in its coarse
chamber whenever it avoids the retained cuff traces. -/
theorem mem_coarse_chamber_of_closure
    (F E : Finset (Classes.Primitive Δ)) (hEF : E ⊆ F) (v : Components Δ F)
    {x : OrbitSurface Δ} (hx : x ∈ closure (componentImage Δ F v)) (hxE : x ∈ complement Δ E) :
    x ∈ componentImage Δ E (nativeCoarsenVertex Δ F E hEF v) := by
  let p : complement Δ E := ⟨x,hxE⟩
  let w := ConnectedComponents.mk p
  have hw : x ∈ componentImage Δ E w := (componentImage_iff Δ E w p).mpr rfl
  have hN := (componentImage_open Δ E w).mem_nhds hw
  obtain ⟨y,hyW,hyF⟩ := mem_closure_iff_nhds.mp hx (componentImage Δ E w) hN
  have hy := native_coarse_chamber_contains_fine Δ F E hEF v hyF
  have he : w = nativeCoarsenVertex Δ F E hEF v := by
    by_contra hn
    exact Set.disjoint_left.mp (componentImages_disjoint Δ E hn) hyW hy
  exact he ▸ hw

end WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge GlobalFactory ConvexDomain IntrinsicBoundary RegionCompletion

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ e, Set.InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd

/-- Each original signed incidence has the whole cuff in its physical
frontier, including both incidences of an individual nonseparating cuff. -/
theorem trace_subset_frontier_side_vertex (e : Fin r × Fin 2) :
    Classes.trace Δ (κ e.1) ⊆ frontier (componentImage Δ F (sideVertex Δ κ hi hs hd e)) := by
  let p := (markedSideEquiv Δ κ hi hs hd).symm e
  let v := p.1
  let z := lift Δ F v
  have hz := lift_mem Δ F v
  let u := boundaryComponentLift Δ F hS hD z hz p.2
  have hu := boundaryComponentLift_spec Δ F hS hD z hz p.2
  have hSig := (catalog_signature Δ F hS hD z hz u).symm
  rw [hu] at hSig
  have hF := markedSideEquiv_forward Δ κ hi hs hd v p.2
  change κ (markedSideEquiv Δ κ hi hs hd p).1 = _ at hF
  rw [(markedSideEquiv Δ κ hi hs hd).apply_symm_apply] at hF
  have he : κ e.1 = u.val.1.val :=
    hF.trans (congrArg (fun s : F × Bool => s.1.val) hSig)
  have hWall : axisLift Δ u.val.1.val u.val.2 ⊆ frontier (pieceDomain Δ F z) := u.property
  change Classes.trace Δ (κ e.1) ⊆ frontier (ambientComponentImage Δ F z)
  rw [frontier_ambientComponentImage Δ F z hz hS hD, he, ←projection_axisLift Δ _ u.val.2]
  exact image_mono hWall

/-- The only points on a physical fine frontier belong to its own
actual incident cuffs. Each point retains the original signed label. -/
theorem mem_frontier_componentImage_exists_side_vertex
    (v : Components Δ F) {q : OrbitSurface Δ} (hq : q ∈ frontier (componentImage Δ F v)) :
    ∃ e : Fin r × Fin 2, sideVertex Δ κ hi hs hd e = v ∧ q ∈ Classes.trace Δ (κ e.1) := by
  let z := lift Δ F v
  have hz := lift_mem Δ F v
  change q ∈ frontier (ambientComponentImage Δ F z) at hq
  rw [frontier_ambientComponentImage Δ F z hz hS hD] at hq
  obtain ⟨x,hx,rfl⟩ := hq
  have hxC : x ∈ upstairsCut Δ F := pieceDomain_frontier_subset_cut Δ F z hz hx
  rw [upstairsCut_eq_union] at hxC
  obtain ⟨L,hL⟩ := mem_iUnion.mp hxC
  obtain ⟨hLF,hxL⟩ := mem_iUnion.mp hL
  obtain ⟨c,hc,γ,rfl⟩ := hLF
  let b : BoundaryCutLift Δ F z := ⟨(⟨c,hc⟩,γ),
    cut_lift_whole_frontier Δ F hS hD z hz c hc γ x hxL hx⟩
  let a := boundaryCutLiftComponent Δ F z b
  let j := markedSideEquiv Δ κ hi hs hd ⟨v,a⟩
  have hSig := catalog_signature Δ F hS hD z hz b
  have hIdx := markedSideEquiv_forward Δ κ hi hs hd v a
  have hRead : κ j.1 = c := hIdx.trans (congrArg (fun s : F × Bool => s.1.val) hSig)
  refine ⟨j,?_ ,?_⟩
  · simp only [sideVertex,j,Equiv.symm_apply_apply]
  · rw [hRead,←projection_axisLift Δ c γ]
    exact mem_image_of_mem _ hxL

/-- Removing an actual cuff always identifies its two former side
vertices, regardless of the other retained cuff lengths. -/
theorem native_coarsen_removed_side_vertices
    (E : Finset (Classes.Primitive Δ)) (hEF : E ⊆ F) (i : Fin r) (hRemove : κ i ∉ E)
    (b b' : Fin 2) :
    nativeCoarsenVertex Δ F E hEF (sideVertex Δ κ hi hs hd (i,b)) =
      nativeCoarsenVertex Δ F E hEF (sideVertex Δ κ hi hs hd (i,b')) := by
  let x := OrbitSurface.projection Δ ((Classes.representative Δ (κ i)).axis 0)
  have hx : x ∈ Classes.trace Δ (κ i) := mem_image_of_mem _ (mem_range_self 0)
  have hxE : x ∈ complement Δ E := by
    rintro ⟨c,hc,hxC⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hEF hc)
    have hne : i ≠ j := fun he => hRemove (he ▸ hc)
    exact Set.disjoint_left.mp (hd i j hne) hx hxC
  have hMem (q : Fin 2) : x ∈ componentImage Δ E
      (nativeCoarsenVertex Δ F E hEF (sideVertex Δ κ hi hs hd (i,q))) :=
    mem_coarse_chamber_of_closure Δ F E hEF _ (frontier_subset_closure
      (trace_subset_frontier_side_vertex Δ κ hi hs hd (i,q) hx)) hxE
  by_contra h
  exact Set.disjoint_left.mp (componentImages_disjoint Δ E h) (hMem b) (hMem b')

/-- Deleting one cuff merges exactly its two original side vertices.
Every other open chamber is unchanged and has a singleton fibre. -/
theorem native_coarsen_erase_eq_iff
    (i : Fin r) (v w : Components Δ F) :
    let E := (F).erase (κ i)
    let f := nativeCoarsenVertex Δ F E (Finset.erase_subset _ _)
    f v = f w ↔ v = w ∨
      (∃ b : Fin 2, sideVertex Δ κ hi hs hd (i,b) = v) ∧
      (∃ b : Fin 2, sideVertex Δ κ hi hs hd (i,b) = w) := by
  intro E f
  have hFront (v : Components Δ F)
      (h : ¬∃ b : Fin 2, sideVertex Δ κ hi hs hd (i,b) = v) :
      frontier (componentImage Δ F v) ⊆ cutTrace Δ E := by
    intro q hq
    obtain ⟨e,he,hq⟩ := mem_frontier_componentImage_exists_side_vertex Δ κ hi hs hd v hq
    have hei : e.1 ≠ i := by
      intro eI
      exact h ⟨e.2, by simpa only [←eI,Prod.eta] using he⟩
    have hc : κ e.1 ∈ F := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    exact ⟨κ e.1,Finset.mem_erase.mpr ⟨hi.ne hei,hc⟩,hq⟩
  constructor
  · intro h
    by_cases he : v = w
    · exact Or.inl he
    · refine Or.inr ⟨?_,?_⟩
      · by_contra h₀
        apply he
        exact ((native_coarsen_vertex_eq_iff_of_retained_frontier Δ F E
          (Finset.erase_subset _ _) v w (hFront v h₀)).mp h.symm).symm
      · by_contra h₁
        apply he
        exact (native_coarsen_vertex_eq_iff_of_retained_frontier Δ F E
          (Finset.erase_subset _ _) w v (hFront w h₁)).mp h
  · rintro (rfl | ⟨⟨b,rfl⟩,⟨b',rfl⟩⟩)
    · rfl
    · exact native_coarsen_removed_side_vertices Δ κ hi hs hd E (Finset.erase_subset _ _)
        i (Finset.notMem_erase _ _) b b'

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
