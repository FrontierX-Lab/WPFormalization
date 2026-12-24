import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.ProperLineStraightening
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.SubsurfaceBoundaryComponents

/-! One separating boundary lift cuts off one whole exterior component. -/

noncomputable section

open Set Topology

namespace WP.V5.Stage1.FGCore

/-- If a piece of the physical frontier separates the whole ambient
space into two open sides, a regular-closed region with connected
interior fills just one side near that piece. The opposite full side
is one exterior component, with exactly that frontier. -/
theorem separating_boundary_cuts_off_component {X : Type*} [TopologicalSpace X]
    (A C U V : Set X) (hA : closure (interior A) = A)
    (hConn : IsPreconnected (interior A)) (hC : C ⊆ frontier A)
    (hU : IsOpen U) (hV : IsOpen V) (hUD : IsConnected U) (hVD : IsConnected V)
    (hDis : Disjoint U V) (hBoth : U ∪ V = Cᶜ)
    (hCU : frontier U = C) (hCV : frontier V = C) :
    ∃ x ∈ Aᶜ, frontier (connectedComponentIn Aᶜ x) = C := by
  have hInside : interior A ⊆ U ∪ V := by
    rw [hBoth]
    intro x hx hxc
    exact disjoint_interior_frontier.le_bot ⟨hx,hC hxc⟩
  have hOutside (B D : Set X) (hInt : interior A ⊆ B) (hOB : IsOpen B)
      (hO : IsOpen D) (hD : IsConnected D) (hD0 : Disjoint B D) (hSep : D ∪ B = Cᶜ)
      (hCD : frontier D = C) :
      ∃ x ∈ Aᶜ, frontier (connectedComponentIn Aᶜ x) = C := by
    have hACl : A ⊆ closure B := hA ▸ closure_mono hInt
    have hDC : D ⊆ Aᶜ := by
      intro x hx hxa
      have hB : x ∈ closure B := hACl hxa
      have hSub : B ⊆ Dᶜ := disjoint_left.mp hD0
      exact closure_minimal hSub hO.isClosed_compl hB hx
    obtain ⟨x,hx⟩ := hD.nonempty
    refine ⟨x,hDC hx,?_⟩
    have hComp : connectedComponentIn Aᶜ x = D := by
      apply le_antisymm _ (hD.isPreconnected.subset_connectedComponentIn hx hDC)
      have hAClosed : IsClosed A := hA ▸ isClosed_closure
      have hCov : connectedComponentIn Aᶜ x ⊆ D ∪ B := by
        rw [hSep]
        intro y hy hc
        exact (connectedComponentIn_subset Aᶜ x hy) (hAClosed.frontier_subset (hC hc))
      exact Or.resolve_right
        (isPreconnected_connectedComponentIn.subset_or_subset hO hOB hD0.symm hCov)
        (fun hSub => hD0.le_bot ⟨hSub (mem_connectedComponentIn (hDC hx)),hx⟩)
    rw [hComp,hCD]
  rcases hConn.subset_or_subset hU hV hDis hInside with h | h
  · exact hOutside U V h hU hV hVD hDis (union_comm _ _ ▸ hBoth) hCV
  · exact hOutside V U h hV hU hUD hDis.symm hBoth hCU

end WP.V5.Stage1.FGCore

namespace WP.V5.Stage1.FGCore

private theorem real_plane_two_sides :
    let L := range ((↑) : ℝ → ℂ)
    let U := {z : ℂ | z.im < 0}
    let V := {z : ℂ | 0 < z.im}
    IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ U ∪ V = Lᶜ ∧ frontier U = L ∧ frontier V = L := by
  let L := range ((↑) : ℝ → ℂ)
  let U := {z : ℂ | z.im < 0}
  let V := {z : ℂ | 0 < z.im}
  let E := Complex.equivRealProdCLM.toHomeomorph
  have hL : L = {z : ℂ | z.im = 0} := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact Complex.ofReal_im t
    · intro hz
      exact ⟨z.re,Complex.ext (by simp) (by simpa using hz.symm)⟩
  have hU : U = E ⁻¹' ((univ : Set ℝ) ×ˢ Iio (0 : ℝ)) := by
    ext z
    change z.im < 0 ↔ z.re ∈ (univ : Set ℝ) ∧ z.im ∈ Iio (0 : ℝ)
    simp
  have hV : V = E ⁻¹' ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := by
    ext z
    change 0 < z.im ↔ z.re ∈ (univ : Set ℝ) ∧ z.im ∈ Ioi (0 : ℝ)
    simp
  change IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
    Disjoint U V ∧ U ∪ V = Lᶜ ∧ frontier U = L ∧ frontier V = L
  refine ⟨isOpen_lt Complex.continuous_im continuous_const,
    isOpen_lt continuous_const Complex.continuous_im,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · rw [hU]
    exact E.isConnected_preimage.mpr (isConnected_univ.prod isConnected_Iio)
  · rw [hV]
    exact E.isConnected_preimage.mpr (isConnected_univ.prod isConnected_Ioi)
  · exact disjoint_left.mpr fun z (h₁ : z.im < 0) (h₂ : 0 < z.im) =>
      (lt_asymm h₁ h₂)
  · rw [hL]
    ext z
    change z.im < 0 ∨ 0 < z.im ↔ ¬ z.im = 0
    exact ⟨fun h he => h.elim (fun hl => hl.ne he) (fun hr => hr.ne he.symm),lt_or_gt_of_ne⟩
  · rw [hU,←E.preimage_frontier,frontier_univ_prod_eq,frontier_Iio,hL]
    ext z
    change (z.re ∈ (univ : Set ℝ) ∧ z.im ∈ ({0} : Set ℝ)) ↔ z.im = 0
    simp
  · rw [hV,←E.preimage_frontier,frontier_univ_prod_eq,frontier_Ioi,hL]
    ext z
    change (z.re ∈ (univ : Set ℝ) ∧ z.im ∈ ({0} : Set ℝ)) ↔ z.im = 0
    simp

/-- A proper embedded line contained in the boundary of a regular-closed
connected-interior planar carrier is exactly the boundary of a full
component on the exterior side of that carrier. -/
theorem proper_line_cuts_off_full_exterior
    (A : Set ℂ) (hA : closure (interior A) = A) (hConn : IsPreconnected (interior A))
    (f : ℝ → ℂ) (hf : IsClosedEmbedding f) (q : ℂ) (hq : q ∉ range f)
    (hBoundary : range f ⊆ frontier A) :
    ∃ x ∈ Aᶜ, frontier (connectedComponentIn Aᶜ x) = range f := by
  obtain ⟨H,hH⟩ := proper_line_plane_straightening f hf q hq
  let L := range ((↑) : ℝ → ℂ)
  let U := {z : ℂ | z.im < 0}
  let V := {z : ℂ | 0 < z.im}
  have hImage : H '' L = range f := by
    ext w
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t,(hH t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨(t : ℂ),mem_range_self t,hH t⟩
  obtain ⟨hU,hV,hUC,hVC,hDis,hBoth,hLU,hLV⟩ := real_plane_two_sides
  have hImageDis : Disjoint (H '' U) (H '' V) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp hDis hx (H.injective he ▸ hy)
  refine separating_boundary_cuts_off_component A (range f) (H '' U) (H '' V)
    hA hConn hBoundary (H.isOpenMap _ hU) (H.isOpenMap _ hV)
    (hUC.image _ H.continuous.continuousOn) (hVC.image _ H.continuous.continuousOn)
    hImageDis ?_ ?_ ?_
  · rw [←image_union,hBoth,H.image_compl,hImage]
  · rw [←H.image_frontier,hLU,hImage]
  · rw [←H.image_frontier,hLV,hImage]

end WP.V5.Stage1.FGCore
