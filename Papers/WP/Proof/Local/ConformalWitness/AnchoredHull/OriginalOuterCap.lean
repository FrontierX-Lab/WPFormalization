import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OuterCapTopology
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FiniteSideUniqueness

/-! The original choice of a finite side containing an embedded geodesic
hull. All sets are regions of the original quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology Classical

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- For a closed hull covered along its frontier by a finite collection of
disjoint simple geodesics contained in the hull, each trace is either
entirely in the frontier or entirely in the interior. A genuine two-sided
collar prevents the outside of the hull from stopping halfway along a waist. -/
theorem actual_frontier_eq_visible_geodesic_traces
    (Y : Set (OrbitSurface Γ)) (hY : IsClosed Y) (F : Finset (Classes.Primitive Γ))
    (hCover : frontier Y ⊆ ⋃ c ∈ F, Classes.trace Γ c)
    (hIn : ∀ c ∈ F, Classes.trace Γ c ⊆ Y)
    (hSimple : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hDisjoint : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d)) :
    frontier Y = ⋃ c ∈ {c ∈ F | (frontier Y ∩ Classes.trace Γ c).Nonempty}, Classes.trace Γ c := by
  classical
  have hWhole (c : Classes.Primitive Γ) (hc : c ∈ F)
      (hMeet : (frontier Y ∩ Classes.trace Γ c).Nonempty) : Classes.trace Γ c ⊆ frontier Y := by
    let T := Classes.trace Γ c
    let W := (⋃ d ∈ F.erase c, Classes.trace Γ d)ᶜ
    have hW : IsOpen W := by
      rw [show W = (FiniteCut.cutTrace Γ (F.erase c))ᶜ by
        change (⋃ d ∈ F.erase c, Classes.trace Γ d)ᶜ = _
        congr 1
        ext u
        constructor
        · intro hu
          obtain ⟨d, hd, ht⟩ := mem_iUnion₂.mp hu
          exact ⟨d, hd, ht⟩
        · rintro ⟨d, hd, ht⟩
          exact mem_iUnion₂.mpr ⟨d, hd, ht⟩]
      exact (FiniteCut.cutTrace_compact Γ (F.erase c)).isClosed.isOpen_compl
    have hTW : T ⊆ W := by
      intro u hu h
      obtain ⟨d, hd, hdT⟩ := mem_iUnion₂.mp h
      exact Set.disjoint_left.mp (hDisjoint c hc d (Finset.mem_of_mem_erase hd)
        (Finset.ne_of_mem_erase hd).symm) hu hdT
    obtain ⟨V, A, _, _, _, hAT, hVCover, hSlice⟩ :=
      actual_simple_waist_collar_sides_with_slices Γ c (hSimple c hc)
    have hParts (b : Bool) (N : Set (OrbitSurface Γ)) (hNW : N ⊆ W)
        (hPre : IsPreconnected (A b ∩ N)) :
        A b ∩ N ⊆ interior Y ∨ A b ∩ N ⊆ Yᶜ := by
      have hSplit : A b ∩ N ⊆ interior Y ∪ Yᶜ := by
        rintro u ⟨huA, huN⟩
        by_contra hu
        have huF : u ∈ frontier Y := by
          rw [frontier, hY.closure_eq]
          exact ⟨by simpa using (fun h : u ∈ Yᶜ => hu (Or.inr h)), fun h => hu (Or.inl h)⟩
        obtain ⟨d, hd, huD⟩ := mem_iUnion₂.mp (hCover huF)
        by_cases he : d = c
        · exact hAT b huA (he ▸ huD)
        · exact hNW huN (mem_iUnion₂.mpr ⟨d, Finset.mem_erase.mpr ⟨he, hd⟩, huD⟩)
      by_cases hN : ((A b ∩ N) ∩ interior Y).Nonempty
      · exact Or.inl (hPre.subset_left_of_subset_union isOpen_interior hY.isOpen_compl
          (disjoint_compl_right.mono_left interior_subset) hSplit hN)
      · exact Or.inr fun u hu => (hSplit hu).elim
          (fun h => False.elim (hN ⟨u, hu, h⟩)) id
    have hNear (p : OrbitSurface Γ) (hp : p ∈ frontier Y) (hpT : p ∈ T) :
        ∃ N ∈ 𝓝 p, T ∩ N ⊆ frontier Y := by
      obtain ⟨N₀, hN₀, hN₀sub, hN₀Pre, _⟩ :=
        hSlice false p hpT W (hW.mem_nhds (hTW hpT))
      obtain ⟨N₁, hN₁, hN₁sub, hN₁Pre, _⟩ :=
        hSlice true p hpT N₀ hN₀
      have h₀W : N₀ ⊆ W := fun _ hp => (hN₀sub hp).2
      have h₁₀ : N₁ ⊆ N₀ := fun _ hp => (hN₁sub hp).2
      have hOutside : ∃ b N, N ∈ 𝓝 p ∧ A b ∩ N ⊆ Yᶜ := by
        rcases hParts false N₀ h₀W hN₀Pre with hA₀ | hA₀
        · rcases hParts true N₁ (h₁₀.trans h₀W) hN₁Pre with hA₁ | hA₁
          · exfalso
            apply hp.2
            rw [mem_interior_iff_mem_nhds]
            apply Filter.mem_of_superset hN₁
            intro q hq
            by_cases hqT : q ∈ T
            · exact hIn c hc hqT
            · obtain ⟨b, hb⟩ := mem_iUnion.mp (hVCover ⟨(hN₁sub hq).1, hqT⟩)
              cases b
              · exact interior_subset (hA₀ ⟨hb, h₁₀ hq⟩)
              · exact interior_subset (hA₁ ⟨hb, hq⟩)
          · exact ⟨true, N₁, hN₁, hA₁⟩
        · exact ⟨false, N₀, hN₀, hA₀⟩
      obtain ⟨b, N, hN, hOutside⟩ := hOutside
      obtain ⟨U, hUN, hU, hpU⟩ := mem_nhds_iff.mp hN
      refine ⟨U, hU.mem_nhds hpU, ?_⟩
      rintro q ⟨hqT, hqU⟩
      rw [frontier, hY.closure_eq]
      refine ⟨hIn c hc hqT, fun hqInt => ?_⟩
      obtain ⟨J, _, hJ, _, z, hzA, hzJ⟩ :=
        hSlice b q hqT (U ∩ interior Y) (inter_mem (hU.mem_nhds hqU)
          (isOpen_interior.mem_nhds hqInt))
      have hzOut := hOutside ⟨hzA, hUN (hJ hzJ).2.1⟩
      exact hzOut (interior_subset (hJ hzJ).2.2)
    have hPreT : IsPreconnected T := by
      rw [show T = Classes.trace Γ c from rfl, Classes.trace, ← Set.range_comp]
      exact isPreconnected_range ((OrbitSurface.continuous_projection Γ).comp
        (Classes.representative Γ c).isometry.continuous)
    let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hPreT
    let B := (Subtype.val : T → OrbitSurface Γ) ⁻¹' frontier Y
    have hBOpen : IsOpen B := by
      rw [isOpen_iff_mem_nhds]
      intro p hp
      obtain ⟨N, hN, hNB⟩ := hNear p.val hp p.property
      exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hN)
        (fun q hq => hNB ⟨q.property, hq⟩)
    have hBClosed : IsClosed B := isClosed_frontier.preimage continuous_subtype_val
    have hBNon : B.Nonempty := by
      obtain ⟨p, hpY, hpT⟩ := hMeet
      exact ⟨⟨p, hpT⟩, hpY⟩
    have hBAll := (show IsClopen B from ⟨hBClosed, hBOpen⟩).eq_univ hBNon
    intro p hp
    exact show (⟨p, hp⟩ : T) ∈ B from hBAll ▸ mem_univ _
  apply Subset.antisymm
  · intro p hp
    obtain ⟨c, hc, hpC⟩ := mem_iUnion₂.mp (hCover hp)
    exact mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, ⟨p, hp, hpC⟩⟩, hpC⟩
  · intro p hp
    obtain ⟨c, hc, hpC⟩ := mem_iUnion₂.mp hp
    exact hWhole c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2 hpC

/-- A finite-area embedded hull with finitely many disjoint simple geodesic
boundary curves lies in the closure of a finite side of one of those same
curves. This uses the actual finite-side existence property and works for
a noncompact hull with cusps. -/
theorem actual_embedded_hull_has_finite_outer_cap
    (hInfinite : OrbitSurface.area Γ univ = ⊤)
    (Y : Set (OrbitSurface Γ)) (hRegular : closure (interior Y) = Y)
    (hInterior : IsConnected (interior Y)) (hYfinite : OrbitSurface.area Γ Y ≠ ⊤)
    {k : ℕ} (c : Fin k → Classes.Primitive Γ)
    (hSimple : ∀ i, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ (c i)).axis)
      (Ico 0 (Classes.length Γ (c i))))
    (hTraces : frontier Y = ⋃ i, Classes.trace Γ (c i))
    (hDisjoint : Pairwise fun i j => Disjoint (Classes.trace Γ (c i)) (Classes.trace Γ (c j)))
    (hFiniteSide : ∀ i, ∃ z ∉ Classes.trace Γ (c i),
      OrbitSurface.area Γ (connectedComponentIn (Classes.trace Γ (c i))ᶜ z) ≠ ⊤) :
    ∃ i : Fin k, ∃ p ∈ interior Y, p ∉ Classes.trace Γ (c i) ∧
      let C := closure (connectedComponentIn (Classes.trace Γ (c i))ᶜ p)
      OrbitSurface.area Γ C ≠ ⊤ ∧ Y ⊆ C ∧ frontier C = Classes.trace Γ (c i) := by
  let : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : PathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.projection_surjective Γ).pathConnectedSpace (OrbitSurface.continuous_projection Γ)
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let T (i : Fin k) := Classes.trace Γ (c i)
  let S (i : Fin k) (q : OrbitSurface Γ) := connectedComponentIn (T i)ᶜ q
  have hYClosed : IsClosed Y := hRegular ▸ isClosed_closure
  have hTraceFront (i : Fin k) : T i ⊆ frontier Y := fun _ h => hTraces.symm ▸ mem_iUnion.mpr ⟨i, h⟩
  have hTraceFinite (i : Fin k) : OrbitSurface.area Γ (T i) < ⊤ :=
    (measure_mono ((hTraceFront i).trans hYClosed.frontier_subset)).trans_lt hYfinite.lt_top
  obtain ⟨p, hp⟩ := hInterior.nonempty
  have hpT (i : Fin k) : p ∉ T i := fun h => disjoint_interior_frontier.le_bot ⟨hp, hTraceFront i h⟩
  have hInt (i : Fin k) : interior Y ⊆ S i p :=
    hInterior.isPreconnected.subset_connectedComponentIn hp
      (fun _ hY hT => disjoint_interior_frontier.le_bot ⟨hY, hTraceFront i hT⟩)
  have hSides (i : Fin k) : ∃ q : OrbitSurface Γ, q ∉ T i ∧ S i p ≠ S i q ∧
      (OrbitSurface.area Γ (S i p) ≠ ⊤ ∨ OrbitSurface.area Γ (S i q) ≠ ⊤) := by
    obtain ⟨z, hz, hzFinite⟩ := hFiniteSide i
    by_cases hEq : S i p = S i z
    · have hpFinite : OrbitSurface.area Γ (S i p) ≠ ⊤ := hEq.symm ▸ hzFinite
      have hOther : ∃ q ∈ (T i)ᶜ, q ∉ S i p := by
        by_contra! h
        have hSub : (T i)ᶜ ⊆ S i p := h
        have hIns : OrbitSurface.area Γ (T i)ᶜ < ⊤ :=
          (measure_mono hSub).trans_lt hpFinite.lt_top
        have hWhole := (measure_union_le (μ := OrbitSurface.area Γ) (T i) (T i)ᶜ).trans_lt
          (ENNReal.add_lt_top.mpr ⟨hTraceFinite i, hIns⟩)
        rw [union_compl_self, hInfinite] at hWhole
        exact (lt_irrefl _) hWhole
      obtain ⟨q, hq, hqC⟩ := hOther
      exact ⟨q, hq, fun he => hqC (he.symm ▸ mem_connectedComponentIn hq), Or.inl hpFinite⟩
    · exact ⟨z, hz, hEq, Or.inr hzFinite⟩
  choose q hq hne hFin using hSides
  have hSpec (i : Fin k) := actual_separating_waist_sides Γ (c i) (hSimple i) p (q i) (hpT i) (hq i) (hne i)
  obtain ⟨i, hiFinite, hYi⟩ :=
    exists_finite_outer_side (OrbitSurface.area Γ) hInfinite Y
      ⟨p, interior_subset hp⟩ hYfinite hRegular T (fun i => S i p) (fun i => S i (q i))
      hTraces hDisjoint hInt (fun i => (hSpec i).1) (fun i => (hSpec i).2.2.1)
      hFin (fun i => (hSpec i).2.1.2)
  let A := S i p
  let B := S i (q i)
  let C := closure A
  have hAf : frontier A = T i := (hSpec i).2.1.1
  have hBf : frontier B = T i := (hSpec i).2.2.1
  have hAOpen : IsOpen A :=
    (hBf ▸ isClosed_frontier : IsClosed (T i)).isOpen_compl.connectedComponentIn
  have hBOpen : IsOpen B :=
    (hAf ▸ isClosed_frontier : IsClosed (T i)).isOpen_compl.connectedComponentIn
  have hCEq : C = A ∪ T i := by rw [show C = closure A from rfl, closure_eq_self_union_frontier, hAf]
  have hBDisj : Disjoint C B := by
    rw [hCEq]
    apply Set.disjoint_left.mpr
    intro w hw hwB
    rcases hw with hwA | hwT
    · exact hne i ((connectedComponentIn_eq hwA).trans (connectedComponentIn_eq hwB).symm)
    · exact (connectedComponentIn_subset _ _ hwB) hwT
  have hIC : interior C = A := by
    apply Subset.antisymm _ (interior_maximal subset_closure hAOpen)
    intro w hw
    rcases (hCEq ▸ interior_subset hw : w ∈ A ∪ T i) with ha | ht
    · exact ha
    · have hwB : w ∈ closure B := frontier_subset_closure (hBf.symm ▸ ht)
      obtain ⟨r, hrC, hrB⟩ := mem_closure_iff.mp hwB (interior C) isOpen_interior hw
      exact (Set.disjoint_left.mp hBDisj (interior_subset hrC) hrB).elim
  have hCFinite : OrbitSurface.area Γ C ≠ ⊤ := by
    rw [hCEq]
    exact ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hiFinite.lt_top, hTraceFinite i⟩)).ne
  have hCF : frontier C = T i := by
    rw [frontier, (isClosed_closure : IsClosed C).closure_eq, hIC, ← hAf]
    exact hAOpen.frontier_eq.symm
  exact ⟨i, p, hp, hpT i, hCFinite, hYi, hCF⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
