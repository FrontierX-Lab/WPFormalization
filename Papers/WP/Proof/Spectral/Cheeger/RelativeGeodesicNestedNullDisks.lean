import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJordanNeighborhood
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGeodesicFamily
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutData
import Mathlib.Analysis.Convex.Contractible

/-! Nesting of the original null members of a smooth multicurve. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Metric _root_.Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicGaussBonnet
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.SimpleLoopPrimitive

local notation "unitDisk" => closedBall (0 : ℂ) 1

private theorem isPreconnected_compl_charted_disk (e : ℂ ≃ₜ ℍ) :
    IsPreconnected ((e '' unitDisk)ᶜ) := by
  have hE : IsPreconnected (unitDiskᶜ) := by
    refine isPreconnected_of_forall_pair (fun x hx y hy => ?_)
    let r := max (dist x 0) (dist y 0) + 1
    have hxR : dist x 0 < r := by
      dsimp [r]
      linarith [le_max_left (dist x 0) (dist y 0)]
    have hyR : dist y 0 < r := by
      dsimp [r]
      linarith [le_max_right (dist x 0) (dist y 0)]
    exact ⟨ball 0 r \ unitDisk, fun _ hz => hz.2, ⟨hxR, hx⟩, ⟨hyR, hy⟩,
      isPreconnected_unit_annulus r⟩
  rw [← e.image_compl]
  exact hE.image _ e.continuous.continuousOn

private theorem charted_disk_frontier_subset_or_subset
    {T : Type*} [TopologicalSpace T]
    {A B : Set T} (hA : IsClosed A) (hB : IsPreconnected B)
    (hDisj : Disjoint B (frontier A)) : B ⊆ interior A ∨ B ⊆ Aᶜ := by
  apply hB.subset_or_subset isOpen_interior hA.isOpen_compl
    (disjoint_left.mpr fun _ hx hy => hy (interior_subset hx))
  intro x hx
  by_cases h : x ∈ A
  · left
    by_contra hInt
    exact disjoint_left.mp hDisj hx ⟨subset_closure h, hInt⟩
  · exact Or.inr h

/-- Two charted Jordan disks in the upper half plane with disjoint
boundaries are disjoint or strictly nested. -/
theorem charted_jordan_disks_disjoint_or_nested (e f : ℂ ≃ₜ ℍ)
    (hDisj : Disjoint (frontier (e '' unitDisk)) (frontier (f '' unitDisk))) :
    Disjoint (e '' unitDisk) (f '' unitDisk) ∨
      e '' unitDisk ⊆ interior (f '' unitDisk) ∨
      f '' unitDisk ⊆ interior (e '' unitDisk) := by
  let A := e '' unitDisk
  let B := f '' unitDisk
  have hA : IsCompact A := (isCompact_closedBall _ _).image e.continuous
  have hB : IsCompact B := (isCompact_closedBall _ _).image f.continuous
  have hBFront : IsPreconnected (frontier B) := by
    rw [← f.image_frontier, frontier_closedBall _ one_ne_zero]
    exact (isConnected_sphere (by simp) (0 : ℂ) (by norm_num : 0 ≤ (1 : ℝ))).isPreconnected.image
      _ f.continuous.continuousOn
  rcases charted_disk_frontier_subset_or_subset hA.isClosed hBFront hDisj.symm with hInside | hOutside
  · have hExtDisj : Disjoint Aᶜ (frontier B) :=
      disjoint_left.mpr fun _ hAc hx => hAc (interior_subset (hInside hx))
    have hExt := charted_disk_frontier_subset_or_subset hB.isClosed
      (isPreconnected_compl_charted_disk e) hExtDisj
    have hExtB : Aᶜ ⊆ Bᶜ := hExt.resolve_left (by
      intro hAbs
      have hUniv : A ∪ B = univ := eq_univ_of_forall fun x => by
        by_cases hx : x ∈ A
        · exact Or.inl hx
        · exact Or.inr (interior_subset (hAbs hx))
      have hComp : IsCompact (univ : Set ℂ) := by
        have h := ((hA.union hB).image e.symm.continuous)
        rwa [hUniv, image_univ_of_surjective e.symm.surjective] at h
      obtain ⟨r, hr⟩ := hComp.isBounded.subset_closedBall (0 : ℂ)
      let R := max r 0 + 1
      have hR0 : 0 ≤ R := by dsimp [R]; linarith [le_max_right r (0 : ℝ)]
      have hRr : r < R := by dsimp [R]; linarith [le_max_left r (0 : ℝ)]
      have hDist : dist (R : ℂ) 0 = R := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0]
      have hBound := mem_closedBall.mp (hr (mem_univ (R : ℂ)))
      exact hRr.not_ge (by simpa only [hDist] using hBound))
    have hBA : B ⊆ A := fun x hx => by
      by_contra h
      exact (hExtB h) hx
    right
    right
    intro x hx
    by_cases h : x ∈ interior B
    · exact interior_mono hBA h
    · exact hInside ⟨subset_closure hx, h⟩
  · have hAConn : IsPreconnected A :=
      (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ e.continuous.continuousOn
    have hADisj : Disjoint A (frontier B) :=
      disjoint_left.mpr fun _ hAx hBx => (hOutside hBx) hAx
    rcases charted_disk_frontier_subset_or_subset hB.isClosed hAConn hADisj with hAB | hAB
    · exact Or.inr (Or.inl hAB)
    · exact Or.inl (disjoint_left.mpr fun _ hx hy => hAB hx hy)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Nesting for the genuine projected disks uses the same original
curves. A deck translate aligns two lifts at a common projected point. -/
theorem projected_jordan_disks_disjoint_or_nested (e f : ℂ ≃ₜ ℍ)
    (hDisj : Disjoint (OrbitSurface.projection Γ '' frontier (e '' unitDisk))
      (OrbitSurface.projection Γ '' frontier (f '' unitDisk))) :
    let A := OrbitSurface.projection Γ '' (e '' unitDisk)
    let B := OrbitSurface.projection Γ '' (f '' unitDisk)
    Disjoint A B ∨ A ⊆ interior B ∨ B ⊆ interior A := by
  let π := OrbitSurface.projection Γ
  let K := e '' unitDisk
  let L := f '' unitDisk
  let A := π '' K
  let B := π '' L
  change Disjoint A B ∨ A ⊆ interior B ∨ B ⊆ interior A
  by_cases h : Disjoint A B
  · exact Or.inl h
  obtain ⟨w, ⟨x, hx, hxw⟩, ⟨y, hy, hyw⟩⟩ := not_disjoint_iff.mp h
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ y x).mp (hyw.trans hxw.symm)
  let T : ℍ ≃ₜ ℍ := Homeomorph.smul (γ : SL(2, ℝ))
  let g := f.trans T
  let M := g '' unitDisk
  have hM : M = T '' L := by
    change (T ∘ f) '' unitDisk = _
    rw [image_comp]
  have hπT : π ∘ T = π := funext (OrbitSurface.projection_smul Γ γ)
  have hProjM : π '' M = B := by rw [hM, ← image_comp, hπT]
  have hProjFrontM : π '' frontier M = π '' frontier L := by
    rw [hM, ← T.image_frontier, ← image_comp, hπT]
  have hDisjKM : Disjoint (frontier K) (frontier M) := by
    refine disjoint_left.mpr fun z hzK hzM => disjoint_left.mp hDisj
      (mem_image_of_mem π hzK) ?_
    rw [← hProjFrontM]
    exact mem_image_of_mem π hzM
  have hXM : x ∈ M := by
    rw [hM]
    exact ⟨y, hy, hγ⟩
  have hOpenImage (S : Set ℍ) : π '' interior S ⊆ interior (π '' S) :=
    interior_maximal (image_mono interior_subset)
      ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ isOpen_interior)
  right
  rcases charted_jordan_disks_disjoint_or_nested e g hDisjKM with hNone | hKM | hMK
  · exact False.elim (disjoint_left.mp hNone hx hXM)
  · left
    rw [← hProjM]
    exact (image_mono hKM).trans (hOpenImage M)
  · right
    rw [← hProjM]
    exact (image_mono hMK).trans (hOpenImage K)

/-- The original Jordan disks of a finite disjoint null family can be
chosen in the physical interior. Their projections form a nested or
disjoint family on the original quotient. -/
theorem exists_charted_nested_null_family
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C) (hNonempty : C.Nonempty)
    (hConvex : Convex ℝ (klein '' C)) {ι : Type*}
    (f : ι → ClosedLoop (OrbitSurface Γ))
    (d : ∀ i, DiskBoundedBy (f i))
    (hInside : ∀ i, (f i).trace ⊆ interior (imageDomain Γ C))
    (hDisj : Pairwise (fun i j => Disjoint (f i).trace (f j).trace)) :
    ∃ e : ι → ℂ ≃ₜ ℍ,
      (∀ i, let K := e i '' unitDisk
        K ⊆ interior C ∧ InjOn (OrbitSurface.projection Γ) K ∧
        OrbitSurface.projection Γ '' K = range (d i).map ∧
        OrbitSurface.projection Γ '' frontier K = (f i).trace) ∧
      Pairwise (fun i j =>
        let A := OrbitSurface.projection Γ '' (e i '' unitDisk)
        let B := OrbitSurface.projection Γ '' (e j '' unitDisk)
        Disjoint A B ∨ A ⊆ interior B ∨ B ⊆ interior A) := by
  classical
  let π := OrbitSurface.projection Γ
  choose e hDisk using fun i => exists_charted_lifted_jordan_disk_in_convex_piece Γ C
    hInv hClosed hNonempty hConvex (f i) (d i) ((hInside i).trans interior_subset)
  refine ⟨e, ?_, ?_⟩
  · intro i
    obtain ⟨hSub, hProj, hImage, hFront⟩ := hDisk i
    refine ⟨?_, hProj, hImage, hFront⟩
    intro x hx
    by_cases h : x ∈ interior (e i '' unitDisk)
    · exact interior_mono hSub h
    · have hxFront : x ∈ frontier (e i '' unitDisk) := ⟨subset_closure hx, h⟩
      have hxImage : π x ∈ (f i).trace := hFront ▸ mem_image_of_mem π hxFront
      rw [← preimage_interior Γ C hInv]
      exact hInside i hxImage
  · intro i j hij
    apply projected_jordan_disks_disjoint_or_nested Γ (e i) (e j)
    rw [(hDisk i).2.2.2, (hDisk j).2.2.2]
    exact hDisj hij

private theorem exists_maximal_disjoint_carriers
    {I T : Type*} [Fintype I] [TopologicalSpace T] (A : I → Set T)
    (hA : Function.Injective A) (hNonempty : ∀ i, (A i).Nonempty)
    (hNested : Pairwise (fun i j =>
      Disjoint (A i) (A j) ∨ A i ⊆ interior (A j) ∨ A j ⊆ interior (A i))) :
    ∃ max : Finset I, (↑max : Set I).PairwiseDisjoint A ∧
      ∀ i, ∃! j, j ∈ max ∧ A i ⊆ A j := by
  classical
  let inner (j : I) := (Finset.univ : Finset I).filter fun k => A k ⊆ A j
  let max := (Finset.univ : Finset I).filter fun j => ∀ k, A j ⊆ A k → A k ⊆ A j
  have hMax : ∀ i : I, ∃ j, j ∈ max ∧ A i ⊆ A j := by
    intro i
    let above := (Finset.univ : Finset I).filter fun k => A i ⊆ A k
    have hi : i ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_rfl⟩
    obtain ⟨j, hj, hCard⟩ := Finset.exists_max_image above (fun k => (inner k).card) ⟨i, hi⟩
    have hjSub := (Finset.mem_filter.mp hj).2
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hjSub⟩
    intro k hJK
    by_contra hKJ
    have hk : k ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjSub.trans hJK⟩
    have hSub : inner j ⊆ inner k := by
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hl).2).trans hJK⟩
    have hNe : inner j ≠ inner k := by
      intro he
      have hkSelf : k ∈ inner k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_rfl⟩
      have hIn : k ∈ inner j := he.symm ▸ hkSelf
      change k ∈ Finset.univ.filter (fun l : I => A l ⊆ A j) at hIn
      exact hKJ (Finset.mem_filter.mp hIn).2
    exact (not_lt_of_ge (hCard k hk))
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub, hNe⟩))
  have hDisj : (↑max : Set I).PairwiseDisjoint A := by
    intro i hi j hj hij
    have hiM := (Finset.mem_filter.mp (show i ∈ max from hi)).2
    have hjM := (Finset.mem_filter.mp (show j ∈ max from hj)).2
    rcases hNested hij with h | h | h
    · exact h
    · have hSub := h.trans interior_subset
      exact False.elim (hij (hA (Subset.antisymm hSub (hiM j hSub))))
    · have hSub := h.trans interior_subset
      exact False.elim (hij (hA (Subset.antisymm (hjM i hSub) hSub)))
  refine ⟨max, hDisj, fun i => ?_⟩
  obtain ⟨j, hj, hIJ⟩ := hMax i
  refine ⟨j, ⟨hj, hIJ⟩, ?_⟩
  intro k hk
  by_contra hK
  obtain ⟨x, hx⟩ := hNonempty i
  exact disjoint_left.mp (hDisj hk.1 hj hK) (hk.2 hx) (hIJ hx)

/-- Each of the original null circles belongs to one outermost disk
of the same family. Outermost projected disks are mutually disjoint. -/
theorem exists_outermost_charted_null_family
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C) (hNonempty : C.Nonempty)
    (hConvex : Convex ℝ (klein '' C)) {I : Type*} [Fintype I]
    (f : I → ClosedLoop (OrbitSurface Γ))
    (d : ∀ i, DiskBoundedBy (f i))
    (hInside : ∀ i, (f i).trace ⊆ interior (imageDomain Γ C))
    (hDisj : Pairwise (fun i j => Disjoint (f i).trace (f j).trace)) :
    ∃ (e : I → ℂ ≃ₜ ℍ) (outermost : Finset I),
      (∀ i, let K := e i '' unitDisk
        K ⊆ interior C ∧ InjOn (OrbitSurface.projection Γ) K ∧
        OrbitSurface.projection Γ '' K = range (d i).map ∧
        OrbitSurface.projection Γ '' frontier K = (f i).trace) ∧
      (↑outermost : Set I).PairwiseDisjoint
        (fun i => OrbitSurface.projection Γ '' (e i '' unitDisk)) ∧
      ∀ i, ∃! j, j ∈ outermost ∧
        OrbitSurface.projection Γ '' (e i '' unitDisk) ⊆
          OrbitSurface.projection Γ '' (e j '' unitDisk) := by
  obtain ⟨e, hDisk, hNested⟩ :=
    exists_charted_nested_null_family Γ C hInv hClosed hNonempty hConvex f d hInside hDisj
  let A (i : I) := OrbitSurface.projection Γ '' (e i '' unitDisk)
  have hTrace (i : I) : frontier (A i) = (f i).trace := by
    change frontier (OrbitSurface.projection Γ '' (e i '' unitDisk)) = _
    rw [(hDisk i).2.2.1, (d i).frontier_eq]
  have hInj : Function.Injective A := by
    intro i j hIJ
    by_contra hne
    have he : (f i).trace = (f j).trace := by rw [← hTrace, hIJ, hTrace]
    have hmem : (f i).map 0 ∈ (f i).trace := mem_range_self 0
    exact disjoint_left.mp (hDisj hne) hmem (he ▸ hmem)
  have hA (i : I) : (A i).Nonempty :=
    ⟨OrbitSurface.projection Γ (e i 0), mem_image_of_mem _
      (mem_image_of_mem _ (mem_closedBall_self zero_le_one))⟩
  obtain ⟨outermost, hOuter, hGroup⟩ := exists_maximal_disjoint_carriers A hInj hA hNested
  exact ⟨e, outermost, hDisk, hOuter, hGroup⟩

/-- A non-null loop disjoint from an original null circle is outside its
entire filled disk. Thus a null block may be treated without passing
through any original essential or peripheral curve. -/
theorem essential_loop_disjoint_from_bounded_disk
    {T : Type*} [MetricSpace T] {f g : ClosedLoop T} (d : DiskBoundedBy f)
    (hg : WP.Topology.SimpleLoopPrimitive.basedClass g ≠ 1)
    (hDisj : Disjoint g.trace f.trace) : Disjoint g.trace (range d.map) := by
  have hNull : g.trace ⊆ range d.map → basedClass g = 1 := by
    intro hSubset
    let b : ClosedDisk ≃ₜ range d.map := d.embedding.toHomeomorph
    let v (t : unitInterval) : range d.map := ⟨g.map t, hSubset (mem_range_self t)⟩
    have hv : Continuous v := g.map.continuous.subtype_mk _
    let g' : ClosedLoop ClosedDisk :=
      ⟨⟨b.symm ∘ v, b.symm.continuous.comp hv⟩,
        congrArg b.symm (Subtype.ext g.closed)⟩
    have he : mapLoop d.map g' = g := by
      apply mapLoop_eq_of_pointwise
      intro t
      exact congrArg (Subtype.val : range d.map → T) (b.apply_symm_apply (v t))
    let : ContractibleSpace ClosedDisk :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have hOne : basedClass (mapLoop d.map g') = 1 := by
      rw [← basedClass_map, show basedClass g' = 1 from Subsingleton.elim _ _, map_one]
      rfl
    exact he ▸ hOne
  let : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hCompact : IsCompact (range d.map) := isCompact_range d.map.continuous
  have hConnected : IsPreconnected g.trace := isPreconnected_range g.map.continuous
  rw [← d.frontier_eq] at hDisj
  rcases charted_disk_frontier_subset_or_subset hCompact.isClosed hConnected hDisj with h | h
  · exact False.elim (hg (hNull (h.trans interior_subset)))
  · exact disjoint_left.mpr fun _ hx hy => h hx hy

/-- The null components of the original finite cut admit disjoint
outermost Jordan carriers. The only classical input is the single-curve
null Jordan theorem on the same quotient. -/
theorem finiteCut_exists_outermost_null_family
    (hJordan : WP.V5.Local.ConformalWitness.LoopSeparation.NullJordanDiskTarget)
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F) {n : ℕ}
    (f : Fin n → ClosedLoop (Space (pieceGroup Δ F z) (pieceDomain Δ F z)))
    (hSimple : ∀ i, (f i).Simple)
    (hNull : ∀ i, basedClass (closedPieceLoopInOrbit (f i)) = 1)
    (hInside : ∀ i, (f i).trace ⊆ relativeInterior (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hDisj : Pairwise (fun i j => Disjoint (f i).trace (f j).trace)) :
    let π := OrbitSurface.projection (pieceGroup Δ F z)
    ∃ (e : Fin n → ℂ ≃ₜ ℍ) (outermost : Finset (Fin n)),
      (∀ i, let K := e i '' unitDisk
        K ⊆ interior (pieceDomain Δ F z) ∧ InjOn π K ∧
        π '' frontier K = Subtype.val '' (f i).trace) ∧
      (↑outermost : Set (Fin n)).PairwiseDisjoint (fun i => π '' (e i '' unitDisk)) ∧
      ∀ i, ∃! j, j ∈ outermost ∧ π '' (e i '' unitDisk) ⊆ π '' (e j '' unitDisk) := by
  classical
  let G := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let g (i : Fin n) := closedPieceLoopInOrbit (f i)
  have hGS (i : Fin n) : (g i).Simple := by
    intro s hs t ht he
    exact hSimple i hs ht (Subtype.ext he)
  have hGTrace (i : Fin n) : (g i).trace = Subtype.val '' (f i).trace :=
    Set.range_comp Subtype.val (f i).map
  have hGInside (i : Fin n) : (g i).trace ⊆ interior (imageDomain G C) := by
    rw [hGTrace i]
    rintro _ ⟨x, hx, rfl⟩
    exact hInside i hx
  have hGDisj : Pairwise (fun i j => Disjoint (g i).trace (g j).trace) := by
    intro i j hij
    rw [hGTrace i, hGTrace j]
    apply disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    exact disjoint_left.mp (hDisj hij) ha ((Subtype.ext he : b = a) ▸ hb)
  let d (i : Fin n) : DiskBoundedBy (g i) := (hJordan G (g i) (hGS i) (hNull i)).some
  obtain ⟨e, outermost, hDisk, hOut, hGroup⟩ :=
    exists_outermost_charted_null_family G C (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) ⟨z, subset_closure (mem_cutComponent Δ F z hz)⟩
      (pieceDomain_klein_convex Δ F z) g d hGInside hGDisj
  refine ⟨e, outermost, fun i => ?_, hOut, hGroup⟩
  exact ⟨(hDisk i).1, (hDisk i).2.1, (hDisk i).2.2.2.trans (hGTrace i)⟩

end WP.Spectral.RelativeGeodesic
