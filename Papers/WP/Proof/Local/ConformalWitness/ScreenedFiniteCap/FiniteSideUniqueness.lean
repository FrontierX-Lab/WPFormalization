import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistCollarSides
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RootFibreArea

/-! The finite-side uniqueness step in X.1, from the true two-sided
ordinary collar and infinite whole hyperbolic area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.Geometry.HyperbolicModel Axial Axial.CyclicCoordinates PrimitiveAxisBridge

theorem component_closure_meets_closed_complement {E : Type*}
    [TopologicalSpace E] [ConnectedSpace E] [LocallyConnectedSpace E]
    (T : Set E) (hT : IsClosed T) (hNon : T.Nonempty) (x : E) (hx : x∉T) :
    (closure (connectedComponentIn Tᶜ x)∩T).Nonempty := by
  let C := connectedComponentIn Tᶜ x
  let u : ↥(Tᶜ) := ⟨x,hx⟩
  have hclosed : IsClosed (connectedComponent u) := isClosed_connectedComponent
  obtain ⟨F,hF,hEq⟩ : ∃ F : Set E,IsClosed F ∧ Subtype.val ⁻¹' F=connectedComponent u :=
    isClosed_induced_iff.mp hclosed
  have hCF : C=F∩Tᶜ := by
    rw [show C=connectedComponentIn Tᶜ x from rfl,connectedComponentIn_eq_image hx,←hEq]
    ext z
    constructor
    · rintro ⟨⟨p,hp⟩,hpF,rfl⟩
      exact ⟨hpF,hp⟩
    · intro hz
      exact ⟨⟨z,hz.2⟩,hz.1,rfl⟩
  by_contra h
  have hC : closure C⊆C := by
    intro p hp
    rw [hCF]
    have hSub : C⊆F := by rw [hCF]; exact inter_subset_left
    refine ⟨closure_minimal hSub hF hp,?_⟩
    intro hpT
    exact h ⟨p,hp,hpT⟩
  have hClopen : IsClopen C := ⟨closure_eq_iff_isClosed.mp (Subset.antisymm hC subset_closure),
    hT.isOpen_compl.connectedComponentIn⟩
  rcases isClopen_iff.mp hClopen with he | he
  · have hMem : x∈C := mem_connectedComponentIn hx
    rw [he] at hMem
    exact hMem.elim
  · obtain ⟨p,hp⟩ := hNon
    have hMem : p∈C := he.symm ▸ mem_univ p
    exact (connectedComponentIn_subset Tᶜ x hMem) hp

private theorem two_collar_sides_exhaust_components {E : Type*}
    [TopologicalSpace E] [ConnectedSpace E] [LocallyConnectedSpace E]
    (T V : Set E) (hT : IsClosed T) (hNon : T.Nonempty) (hV : IsOpen V) (hTV : T⊆V)
    (A : Bool→Set E) (hA : ∀ b,IsPreconnected (A b)) (hAP : ∀ b,A b⊆Tᶜ)
    (hCover : V∩Tᶜ⊆⋃ b,A b) (x y : E) (hx : x∉T) (hy : y∉T)
    (hne : connectedComponentIn Tᶜ x≠connectedComponentIn Tᶜ y) :
    Tᶜ=connectedComponentIn Tᶜ x ∪ connectedComponentIn Tᶜ y := by
  have hSide (z : E) (hz : z∉T) : ∃ b : Bool,∃ p∈A b,p∈connectedComponentIn Tᶜ z := by
    obtain ⟨q,hq,hqT⟩ := component_closure_meets_closed_complement T hT hNon z hz
    obtain ⟨p,hpV,hpC⟩ := mem_closure_iff.mp hq V hV (hTV hqT)
    obtain ⟨b,hpB⟩ := mem_iUnion.mp (hCover ⟨hpV,connectedComponentIn_subset Tᶜ z hpC⟩)
    exact ⟨b,p,hpB,hpC⟩
  have hSame (b : Bool) {p q z w : E} (hp : p∈A b) (hq : q∈A b)
      (hpz : p∈connectedComponentIn Tᶜ z) (hqw : q∈connectedComponentIn Tᶜ w) :
      connectedComponentIn Tᶜ z=connectedComponentIn Tᶜ w := by
    rw [connectedComponentIn_eq hpz,connectedComponentIn_eq hqw]
    exact connectedComponentIn_eq ((hA b).subset_connectedComponentIn hp (hAP b) hq)
  obtain ⟨b,p,hp,hpx⟩ := hSide x hx
  obtain ⟨d,q,hq,hqy⟩ := hSide y hy
  have hBD : b≠d := fun e=>hne (hSame d (e ▸ hp) hq hpx hqy)
  apply Subset.antisymm
  · intro z hz
    obtain ⟨f,r,hr,hrz⟩ := hSide z hz
    have hf : f=b ∨ f=d := by cases f <;> cases b <;> cases d <;> simp_all
    rcases hf with he|he
    · exact Or.inl ((hSame b (he ▸ hr) hp hrz hpx) ▸ mem_connectedComponentIn hz)
    · exact Or.inr ((hSame d (he ▸ hr) hq hrz hqy) ▸ mem_connectedComponentIn hz)
  · exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)

/-- Two distinct finite-area sides cannot have the same actual simple waist
on an infinite-area surface. The sides are the genuine connected components
of the waist complement, with the same ambient hyperbolic area. -/
theorem actual_simple_waist_finite_side_unique (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (c : Classes.Primitive Δ)
    (hSimple : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c))) (hArea : OrbitSurface.area Δ univ=⊤)
    (x y : OrbitSurface Δ) (hx : x∉Classes.trace Δ c) (hy : y∉Classes.trace Δ c)
    (hxA : OrbitSurface.area Δ (connectedComponentIn (Classes.trace Δ c)ᶜ x)≠⊤)
    (hyA : OrbitSurface.area Δ (connectedComponentIn (Classes.trace Δ c)ᶜ y)≠⊤) :
    connectedComponentIn (Classes.trace Δ c)ᶜ x=connectedComponentIn (Classes.trace Δ c)ᶜ y := by
  let : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : PathConnectedSpace (OrbitSurface Δ) :=
    (OrbitSurface.projection_surjective Δ).pathConnectedSpace (OrbitSurface.continuous_projection Δ)
  let : LocallyPathConnectedSpace (OrbitSurface Δ) :=
    (OrbitSurface.isOpenQuotientMap_projection Δ).isQuotientMap.locallyPathConnectedSpace
  let T := Classes.trace Δ c
  have hK : IsCompact T := by
    rw [show T=Classes.trace Δ c from rfl,FiniteCut.trace_eq_projection_fundamentalSegment]
    exact (FiniteCut.fundamentalSegment_compact Δ c).image (OrbitSurface.continuous_projection Δ)
  have hNon : T.Nonempty := (range_nonempty _).image _
  have hZero : OrbitSurface.area Δ T=0 := by
    have h := actual_primitive_root_fibre_area_le Δ c 0
    simp only [Real.sinh_zero,mul_zero,ENNReal.ofReal_zero] at h
    apply nonpos_iff_eq_zero.mp ((measure_mono ?_).trans h)
    exact fun _ hp => (infDist_zero_of_mem hp).le
  obtain ⟨V,A,hV,hTV,hA,hAP,hCover⟩ := actual_simple_waist_open_collar_sides Δ c hSimple
  by_contra hne
  have hEq : Tᶜ = connectedComponentIn Tᶜ x ∪ connectedComponentIn Tᶜ y :=
    two_collar_sides_exhaust_components T V hK.isClosed hNon hV hTV A hA hAP hCover x y hx hy hne
  have hF : OrbitSurface.area Δ Tᶜ<⊤ := by
    rw [hEq]
    exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr hxA,lt_top_iff_ne_top.mpr hyA⟩)
  have hAll := (measure_union_le (μ:=OrbitSurface.area Δ) T Tᶜ).trans_lt
    (ENNReal.add_lt_top.mpr ⟨by rw [hZero]; exact ENNReal.zero_lt_top,hF⟩)
  rw [union_compl_self,hArea] at hAll
  exact lt_irrefl _ hAll

/-- When an actual simple waist separates, each genuine side has precisely
that waist as its frontier, and every point of the waist admits arbitrarily
small connected slices in either side. -/
theorem actual_separating_waist_sides (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (c : Classes.Primitive Δ)
    (hSimple : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c))) (x y : OrbitSurface Δ)
    (hx : x ∉ Classes.trace Δ c) (hy : y ∉ Classes.trace Δ c)
    (hne : connectedComponentIn (Classes.trace Δ c)ᶜ x ≠ connectedComponentIn (Classes.trace Δ c)ᶜ y) :
    let T := Classes.trace Δ c
    let C := connectedComponentIn Tᶜ
    let Good (z : OrbitSurface Δ) := frontier (C z) = T ∧
      ∀ p ∈ T, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (C z ∩ V)
    C x ∪ C y = Tᶜ ∧ Good x ∧ Good y := by
  let : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : PathConnectedSpace (OrbitSurface Δ) :=
    (OrbitSurface.projection_surjective Δ).pathConnectedSpace (OrbitSurface.continuous_projection Δ)
  let : LocallyPathConnectedSpace (OrbitSurface Δ) :=
    (OrbitSurface.isOpenQuotientMap_projection Δ).isQuotientMap.locallyPathConnectedSpace
  let T := Classes.trace Δ c
  let C := connectedComponentIn Tᶜ
  have hK : IsCompact T := by
    rw [show T = Classes.trace Δ c from rfl, FiniteCut.trace_eq_projection_fundamentalSegment]
    exact (FiniteCut.fundamentalSegment_compact Δ c).image (OrbitSurface.continuous_projection Δ)
  have hNon : T.Nonempty := (range_nonempty _).image _
  obtain ⟨V, A, hV, hTV, hA, hAP, hCover, hSlice⟩ :=
    actual_simple_waist_collar_sides_with_slices Δ c hSimple
  have hExhaust : C x ∪ C y = Tᶜ :=
    (two_collar_sides_exhaust_components T V hK.isClosed hNon hV hTV A hA hAP hCover x y hx hy hne).symm
  have hOpen (z : OrbitSurface Δ) : IsOpen (C z) := hK.isClosed.isOpen_compl.connectedComponentIn
  have hAttach (z : OrbitSurface Δ) (hz : z ∉ T) :
      ∃ b : Bool, (A b ∩ C z).Nonempty ∧ A b ⊆ C z := by
    obtain ⟨q, hq, hqT⟩ := component_closure_meets_closed_complement T hK.isClosed hNon z hz
    obtain ⟨p, hpV, hpC⟩ := mem_closure_iff.mp hq V hV (hTV hqT)
    obtain ⟨b, hpB⟩ := mem_iUnion.mp (hCover ⟨hpV, connectedComponentIn_subset Tᶜ z hpC⟩)
    refine ⟨b, ⟨p, hpB, hpC⟩, ?_⟩
    change A b ⊆ connectedComponentIn Tᶜ z
    rw [connectedComponentIn_eq hpC]
    exact (hA b).subset_connectedComponentIn hpB (hAP b)
  have hFirst (u v : OrbitSurface Δ) (hu : u ∉ T) (hv : v ∉ T)
      (huv : C u ≠ C v) (hPair : C u ∪ C v = Tᶜ) :
      frontier (C u) = T ∧
      ∀ p ∈ T, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (C u ∩ V) := by
    have hDis : Disjoint (C u) (C v) := Set.disjoint_left.mpr fun _ hpU hpV =>
      huv ((connectedComponentIn_eq hpU).trans (connectedComponentIn_eq hpV).symm)
    obtain ⟨b, ⟨q, hqA, _hqU⟩, hAU⟩ := hAttach u hu
    obtain ⟨d, ⟨r, hrA, _hrV⟩, hAV⟩ := hAttach v hv
    have hbd : b ≠ d := fun he => Set.disjoint_left.mp hDis (hAU hqA) (hAV (he ▸ hqA))
    have hCut (p : OrbitSurface Δ) (hp : p ∈ T) (V₀ : Set (OrbitSurface Δ))
        (hV₀ : V₀ ∈ 𝓝 p) : ∃ N ∈ 𝓝 p, N ⊆ V₀ ∧
        IsPreconnected (C u ∩ N) ∧ (C u ∩ N).Nonempty := by
      obtain ⟨N, hN, hNV, hPre, hNonempty⟩ := hSlice b p hp V₀ hV₀
      have he : C u ∩ N = A b ∩ N := by
        apply Subset.antisymm _ (inter_subset_inter_left _ hAU)
        rintro a ⟨haC, haN⟩
        have haV : a ∈ V := (hNV haN).1
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover ⟨haV, connectedComponentIn_subset _ _ haC⟩)
        have hCases : i = b ∨ i = d := by cases b <;> cases d <;> cases i <;> simp_all
        rcases hCases with h | h
        · exact ⟨h ▸ hi, haN⟩
        · exact (Set.disjoint_left.mp hDis haC (hAV (h ▸ hi))).elim
      rw [← he] at hPre hNonempty
      exact ⟨N, hN, fun _ h => (hNV h).2, hPre, hNonempty⟩
    refine ⟨?_, fun p hp V₀ hV₀ => ?_⟩
    · apply Subset.antisymm
      · intro p hp
        by_contra hpT
        have hpPair : p ∈ C u ∪ C v := hPair.symm ▸ (show p ∈ Tᶜ from hpT)
        rw [(hOpen u).frontier_eq] at hp
        rcases hpPair with hpU | hpV
        · exact hp.2 hpU
        · obtain ⟨w, hwV, hwU⟩ := mem_closure_iff.mp hp.1 (C v) (hOpen v) hpV
          exact Set.disjoint_left.mp hDis hwU hwV
      · intro p hp
        rw [(hOpen u).frontier_eq]
        refine ⟨mem_closure_iff_nhds.mpr ?_, fun he => (connectedComponentIn_subset _ _ he) hp⟩
        intro V₀ hV₀
        obtain ⟨N, _, hN₀, _, w, hwU, hwN⟩ := hCut p hp V₀ hV₀
        exact ⟨w, hN₀ hwN, hwU⟩
    · obtain ⟨N, hN, hN₀, hPre, _⟩ := hCut p hp V₀ hV₀
      exact ⟨N, hN, hN₀, hPre⟩
  exact ⟨hExhaust, hFirst x y hx hy hne hExhaust,
    hFirst y x hy hx hne.symm (by rw [union_comm]; exact hExhaust)⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
