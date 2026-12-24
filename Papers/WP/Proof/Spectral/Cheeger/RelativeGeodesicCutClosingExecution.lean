import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActiveCuffBudget
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskRemoval
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskNeighborhood
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFiniteStrips
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTraceLimit

/-! Combining the three geometric operations in M.1 Step 2.
The inputs describe chosen geometric regions and local changes on the
original piece. Producing these inputs for every smooth cut is a separate
geometric obligation. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Metric unitInterval _root_.Topology
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)

local notation "X" => Space Γ C
local notation "μ" => canonicalArea Γ C
local notation "ν" => (Measure.hausdorffMeasure 1 : Measure X)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The original relative interface meets the physical boundary at finitely
many endpoints. In particular it cannot contain a positive waist trace. -/
theorem smoothRelativeCut_finite_boundary_frontier {D : Set X}
    (hD : SmoothRelativeCut Γ C D) : (frontier D \ relativeInterior Γ C).Finite := by
  obtain ⟨_, _, n, m, f, a, hf, ha, _, _, _, hFront⟩ := hD
  let endpoints : Fin m × Fin 2 → X := fun (j, k) => if k = 0 then a j 0 else a j 1
  refine (finite_range endpoints).subset ?_
  intro x hx
  have hIn := hx.1
  rw [hFront] at hIn
  rcases hIn with hIn | hIn
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hIn
    exact False.elim (hx.2 ((hf i).2.2 hi))
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hIn
    by_cases h0 : t = 0
    · exact ⟨(j, 0), by simp [endpoints, h0]⟩
    by_cases h1 : t = 1
    · exact ⟨(j, 1), by simp [endpoints, h1]⟩
    exact False.elim (hx.2 ((ha j).2.2.2.1 t
      ⟨lt_of_le_of_ne t.property.1 (fun h => h0 h.symm),
        lt_of_le_of_ne t.property.2 h1⟩))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- An injectively parameterized physical waist sees a Lebesgue-null old
frontier, so the seam limit can use the shorter of its two traces. -/
theorem smoothRelativeCut_waist_frontier_null {D : Set X}
    (hD : SmoothRelativeCut Γ C D) (φ : ℝ × ℝ → X)
    (hInjective : InjOn (fun θ : ℝ => φ (0, θ)) (Ico (0 : ℝ) 1))
    (hWaist : ∀ θ ∈ Ico (0 : ℝ) 1, φ (0, θ) ∉ relativeInterior Γ C) :
    volume (stripAngularTrace φ (frontier D) 0) = 0 := by
  let A := stripAngularTrace φ (frontier D) 0
  have hA : (fun θ : ℝ => φ (0, θ)) '' A ⊆ frontier D \ relativeInterior Γ C := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨hθ.2, hWaist θ hθ.1⟩
  exact (((smoothRelativeCut_finite_boundary_frontier Γ C hD).subset hA).of_finite_image
    (hInjective.mono (show A ⊆ Ico (0 : ℝ) 1 from inter_subset_left))).measure_zero _

/-- Finite geometric disk regions with connected exposed outer sides.
Each charge uses a distinct original part of the physical interior
interface. -/
structure DiskClearingGeometry (D : Set X) where
  count : ℕ
  disk : Fin count → Set X
  neighborhood : Fin count → Set X
  chargedTrace : Fin count → Set X
  closed_disk : ∀ i, IsClosed (disk i)
  open_neighborhood : ∀ i, IsOpen (neighborhood i)
  disk_inside : ∀ i, disk i ⊆ neighborhood i
  connected_shell : ∀ i, IsPreconnected (neighborhood i \ disk i)
  free_shell : ∀ i, Disjoint (neighborhood i \ disk i) (frontier D)
  measurable_trace : ∀ i, MeasurableSet (chargedTrace i)
  trace_in_frontier : ∀ i, chargedTrace i ⊆ frontier D ∩ relativeInterior Γ C
  disjoint_traces : Pairwise (fun i j => Disjoint (chargedTrace i) (chargedTrace j))
  disk_area_le : ∀ i, (μ).real (disk i) ≤ 2 * (ν (chargedTrace i)).toReal

private theorem regular_open_of_local_agreement {T : Type*} [TopologicalSpace T]
    {D E U : Set T} (hD : interior (closure D) = D) (hE : IsOpen E) (hU : IsOpen U)
    (hFront : frontier E ⊆ U) (hAgree : E ∩ U = D ∩ U) :
    interior (closure E) = E := by
  apply subset_antisymm _ (interior_maximal subset_closure hE)
  intro x hx
  by_contra hn
  have hxU : x ∈ U := hFront ⟨interior_subset hx, fun hy => hn (interior_subset hy)⟩
  have hCL : interior (closure E) ∩ U ⊆ closure D := by
    intro y hy
    apply _root_.mem_closure_iff.mpr
    intro V hV hyV
    obtain ⟨z, hzVU, hzE⟩ := _root_.mem_closure_iff.mp (interior_subset hy.1) (V ∩ U)
      (hV.inter hU) ⟨hyV, hy.2⟩
    exact ⟨z, hzVU.1, (hAgree.subset ⟨hzE, hzVU.2⟩).1⟩
  have hxI : x ∈ interior (closure D) :=
    interior_maximal hCL (isOpen_interior.inter hU) ⟨hx, hxU⟩
  exact hn (hAgree.symm.subset ⟨hD.subset hxI, hxU⟩).1

private theorem remove_regular_disks {T ι : Type*} [TopologicalSpace T] [MeasurableSpace T]
    (m : Measure T) [IsFiniteMeasure m]
    (D : Set T) (hD : IsOpen D) (hReg : interior (closure D) = D)
    (s : Finset ι) (K U : ι → Set T)
    (hK : ∀ i ∈ s, IsClosed (K i)) (hU : ∀ i ∈ s, IsOpen (U i))
    (hKU : ∀ i ∈ s, K i ⊆ U i) (hConn : ∀ i ∈ s, IsPreconnected (U i \ K i))
    (hFree : ∀ i ∈ s, Disjoint (U i \ K i) (frontier D)) :
    ∃ E : Set T, IsOpen E ∧ interior (closure E) = E ∧
      frontier E = frontier D \ (⋃ i ∈ s, K i) ∧
      |m.real E - m.real D| ≤ ∑ i ∈ s, m.real (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨D, hD, hReg, by simp, by simp⟩
  | @insert i s hi ih =>
    have hmem {j : ι} (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hii : i ∈ insert i s := Finset.mem_insert_self i s
    obtain ⟨E, hE, hER, hEF, hEA⟩ := ih
      (fun j hj => hK j (hmem hj)) (fun j hj => hU j (hmem hj))
      (fun j hj => hKU j (hmem hj)) (fun j hj => hConn j (hmem hj))
      (fun j hj => hFree j (hmem hj))
    have hEi : Disjoint (U i \ K i) (frontier E) :=
      (hFree i hii).mono_right (hEF ▸ sdiff_subset)
    obtain ⟨B, hSide, hB, hBF⟩ := remove_closed_disk_frontier E (K i) (U i)
      hE (hK i hii) (hU i hii) (hKU i hii) (hConn i hii) hEi
    have hAgree : B ∩ (K i)ᶜ = E ∩ (K i)ᶜ := by
      rcases hSide with hh | hh
      · rw [hh]
        ext x
        simp only [mem_inter_iff, mem_union, mem_compl_iff]
        tauto
      · rw [hh]
        ext x
        simp only [mem_inter_iff, mem_sdiff, mem_compl_iff]
        tauto
    have hBR := regular_open_of_local_agreement hER hB (hK i hii).isOpen_compl
      (hBF ▸ fun _ hx => hx.2) hAgree
    have hBarea := area_change_after_strip_assignment m E (K i)
    rw [(hK i hii).closure_eq] at hBarea
    have hBA : |m.real B - m.real E| ≤ m.real (K i) :=
      hSide.elim (· ▸ hBarea.1) (· ▸ hBarea.2)
    refine ⟨B, hB, hBR, ?_, ?_⟩
    · rw [hBF, hEF, Finset.set_biUnion_insert, sdiff_sdiff, union_comm]
    · rw [Finset.sum_insert hi]
      exact (abs_sub_le _ _ _).trans (add_le_add hBA hEA)

/-- The disk-side modifications give exact frontier removal and the
paper's total area loss. Only the original physical interface pays. -/
theorem disk_clearing_geometry_execute [IsFiniteMeasure μ] {D : Set X}
    (hD : IsOpen D) (hReg : interior (closure D) = D) (hFin : relativeCutLength Γ C D ≠ ⊤)
    (P : DiskClearingGeometry Γ C D) :
    ∃ E : Set X, IsOpen E ∧ interior (closure E) = E ∧
      frontier E = frontier D \ (⋃ i, P.disk i) ∧
      relativeCutLength Γ C E ≤ relativeCutLength Γ C D ∧
      |(μ).real E - (μ).real D| ≤ 2 * (relativeCutLength Γ C D).toReal := by
  obtain ⟨E, he, hEReg, hFront, hA⟩ := remove_regular_disks μ
    D hD hReg Finset.univ P.disk P.neighborhood (fun i _ => P.closed_disk i)
    (fun i _ => P.open_neighborhood i) (fun i _ => P.disk_inside i)
    (fun i _ => P.connected_shell i) (fun i _ => P.free_shell i)
  have hf (i : Fin P.count) : ν (P.chargedTrace i) ≠ ⊤ :=
    ne_top_of_le_ne_top hFin (measure_mono (P.trace_in_frontier i))
  have hPair : PairwiseDisjoint (↑(Finset.univ : Finset (Fin P.count))) P.chargedTrace :=
    fun _ _ _ _ hne => P.disjoint_traces hne
  have hSum : ∑ i, (ν (P.chargedTrace i)).toReal ≤ (relativeCutLength Γ C D).toReal := by
    rw [← ENNReal.toReal_sum (fun i _ => hf i),
      ← measure_biUnion_finset hPair (fun i _ => P.measurable_trace i)]
    exact ENNReal.toReal_mono hFin (measure_mono (iUnion₂_subset (fun i _ =>
      P.trace_in_frontier i)))
  have hFront' : frontier E = frontier D \ (⋃ i, P.disk i) := by simpa using hFront
  refine ⟨E, he, hEReg, hFront', ?_, hA.trans ?_⟩
  · exact measure_mono (inter_subset_inter_left _ (hFront' ▸ sdiff_subset))
  · exact removed_disk_area_budget (fun i => (ν (P.chargedTrace i)).toReal)
      (fun i => (μ).real (P.disk i)) P.disk_area_le hSum

private theorem component_disjoint_or_inside_disk {T : Type*} [TopologicalSpace T]
    {A K : Set T} (hA : IsPreconnected A) (hK : IsClosed K)
    (hAvoid : Disjoint A (frontier K)) :
    A ⊆ K ∨ Disjoint A K := by
  have hSub : A ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hxK : x ∈ K
    · left
      by_contra h
      exact Set.disjoint_left.mp hAvoid hx ⟨subset_closure hxK, h⟩
    · exact Or.inr hxK
  have hDisj : Disjoint (interior K) Kᶜ := disjoint_compl_right.mono_left interior_subset
  obtain hi | ho := hA.subset_or_subset isOpen_interior hK.isOpen_compl hDisj hSub
  · exact Or.inl (hi.trans interior_subset)
  · exact Or.inr (Set.disjoint_left.mpr (fun _ hx => ho hx))

/-- The relative exterior shell is the exterior half of a small tubular
strip of the exposed arc. Properness of the disk on both sides of its
relative frontier determines that half. -/
theorem exists_relative_disk_shell_from_arc_tube
    {T : Type*} [TopologicalSpace T] (a : C(I, T)) (K W : Set T)
    (hK : IsClosed K) (hReg : closure (interior K) = K)
    (hFront : frontier K = range a) (hKW : K ⊆ W)
    (e : I × Ioo (-1 : ℝ) 1 → T) (he : IsOpenEmbedding e)
    (heW : range e ⊆ W) (hZero : ∀ t, e (t, ⟨0, by norm_num⟩) = a t) :
    ∃ U : Set T, IsOpen U ∧ K ⊆ U ∧ U ⊆ W ∧ IsPreconnected (U \ K) := by
  let Z := Ioo (-1 : ℝ) 1
  let Splus : Set (I × Z) := univ ×ˢ {r : Z | 0 < (r : ℝ)}
  let Sminus : Set (I × Z) := univ ×ˢ {r : Z | (r : ℝ) < 0}
  let Vplus := e '' Splus
  let Vminus := e '' Sminus
  have hPlus : IsPreconnected Vplus := by
    apply IsPreconnected.image _ _ he.continuous.continuousOn
    apply isPreconnected_univ.prod
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have h : (Subtype.val : Z → ℝ) '' {r : Z | 0 < (r : ℝ)} = Ioo 0 1 := by
      ext r
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨hu, u.property.2⟩,
        fun hr => ⟨⟨r, ⟨by linarith [hr.1], hr.2⟩⟩, hr.1, rfl⟩⟩
    rw [h]
    exact isPreconnected_Ioo
  have hMinus : IsPreconnected Vminus := by
    apply IsPreconnected.image _ _ he.continuous.continuousOn
    apply isPreconnected_univ.prod
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have h : (Subtype.val : Z → ℝ) '' {r : Z | (r : ℝ) < 0} = Ioo (-1 : ℝ) 0 := by
      ext r
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u.property.1, hu⟩,
        fun hr => ⟨⟨r, ⟨hr.1, by linarith [hr.2]⟩⟩, hr.2, rfl⟩⟩
    rw [h]
    exact isPreconnected_Ioo
  have hDisjPlus : Disjoint Vplus (frontier K) := by
    rw [hFront]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨t, r⟩, htr, rfl⟩ ⟨s, hs⟩
    have h := congrArg (fun p : I × Z => (p.2 : ℝ)) (he.injective ((hZero s).trans hs))
    exact (ne_of_gt htr.2) h.symm
  have hDisjMinus : Disjoint Vminus (frontier K) := by
    rw [hFront]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨t, r⟩, htr, rfl⟩ ⟨s, hs⟩
    have h := congrArg (fun p : I × Z => (p.2 : ℝ)) (he.injective ((hZero s).trans hs))
    exact (ne_of_lt htr.2) h.symm
  have hImagePlus : Vplus ⊆ range e := image_subset_range _ _
  have hImageMinus : Vminus ⊆ range e := image_subset_range _ _
  have hArc : range a ⊆ range e := by rintro _ ⟨t, rfl⟩; exact ⟨_, hZero t⟩
  have hImage : range e = range a ∪ (Vplus ∪ Vminus) := by
    refine Subset.antisymm ?_ (union_subset hArc (union_subset hImagePlus hImageMinus))
    rintro _ ⟨⟨t, r⟩, rfl⟩
    rcases lt_trichotomy (r : ℝ) 0 with hNeg | hEqu | hPos
    · exact Or.inr (Or.inr ⟨(t, r), ⟨mem_univ _, hNeg⟩, rfl⟩)
    · have zeroMem : (0 : ℝ) ∈ Z := by change (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1; norm_num
      have hr : r = (⟨0, zeroMem⟩ : Z) := Subtype.ext hEqu
      exact Or.inl ⟨t, hr ▸ (hZero t).symm⟩
    · exact Or.inr (Or.inl ⟨(t, r), ⟨mem_univ _, hPos⟩, rfl⟩)
  let U := interior K ∪ range e
  have hTubeOpen : IsOpen (range e) := he.isOpen_range
  have hU : IsOpen U := isOpen_interior.union hTubeOpen
  have hArcK : range a ⊆ K := hFront ▸ frontier_subset_closure.trans hK.closure_eq.subset
  have hKU : K ⊆ U := by
    intro x hx
    by_cases hi : x ∈ interior K
    · exact Or.inl hi
    · exact Or.inr (hArc (hFront ▸ (show x ∈ frontier K from ⟨subset_closure hx, hi⟩)))
  refine ⟨U, hU, hKU, union_subset (interior_subset.trans hKW) heW, ?_⟩
  have hExt (A B : Set T) (hA : A ⊆ K) (hB : Disjoint B K)
      (hU' : range e = range a ∪ (A ∪ B)) : U \ K = B := by
    rw [show U = interior K ∪ range e from rfl, hU']
    refine Subset.antisymm ?_ (fun x hx =>
      ⟨Or.inr (Or.inr (Or.inr hx)), Set.disjoint_left.mp hB hx⟩)
    rintro x ⟨hx, hnx⟩
    rcases hx with hx | hx | hx | hx
    · exact (hnx (interior_subset hx)).elim
    · exact (hnx (hArcK hx)).elim
    · exact (hnx (hA hx)).elim
    · exact hx
  have hxF : a 0 ∈ frontier K := hFront.symm ▸ mem_range_self 0
  have hxT : a 0 ∈ range e := hArc (mem_range_self 0)
  have hNotBothIn (hP : Vplus ⊆ K) (hM : Vminus ⊆ K) : False := by
    have hT : range e ⊆ K := hImage ▸ union_subset hArcK (union_subset hP hM)
    exact hxF.2 (interior_maximal hT hTubeOpen hxT)
  have hNotBothOut (hP : Disjoint Vplus K) (hM : Disjoint Vminus K) : False := by
    have hxCl : a 0 ∈ closure (interior K) := by
      rw [hReg]
      exact hArcK (mem_range_self 0)
    obtain ⟨x, hx, hxI⟩ := _root_.mem_closure_iff.mp hxCl (range e) hTubeOpen hxT
    rw [hImage] at hx
    rcases hx with hx | hx | hx
    · exact (hFront.symm ▸ hx : x ∈ frontier K).2 hxI
    · exact Set.disjoint_left.mp hP hx (interior_subset hxI)
    · exact Set.disjoint_left.mp hM hx (interior_subset hxI)
  obtain hP | hP := component_disjoint_or_inside_disk hPlus hK hDisjPlus <;>
    obtain hM | hM := component_disjoint_or_inside_disk hMinus hK hDisjMinus
  · exact (hNotBothIn hP hM).elim
  · rw [hExt Vplus Vminus hP hM hImage]
    exact hMinus
  · rw [hExt Vminus Vplus hM hP (hImage.trans (congrArg (fun S => range a ∪ S) (union_comm _ _)))]
    exact hPlus
  · exact (hNotBothOut hP hM).elim

/-- Build the escape-free disk collection from the disks of the original
short returning arcs. The prescribed neighborhoods may be chosen
independently, even when one disk encloses another interface component. -/
theorem select_relative_disk_clearing {n m : ℕ}
    (f : Fin n → ClosedLoop X) (a : Fin m → C(I, X))
    (ha : ∀ j, smoothProperArc Γ C (a j))
    (haa : Pairwise (fun i j => Disjoint (range (a i)) (range (a j))))
    (hfa : ∀ i j, Disjoint (f i).trace (range (a j)))
    {D : Set X} (hDF : frontier D = (⋃ i, (f i).trace) ∪ ⋃ j, range (a j))
    (remove : Finset (Fin m))
    (disk : ∀ j ∈ remove, ∃ K : Set X, IsClosed K ∧ closure (interior K) = K ∧
      frontier K = range (a j) ∧
      (μ).real K ≤ 2 * (ν (range (a j) ∩ relativeInterior Γ C)).toReal)
    (neatTube : ∀ (arc : C(I, X)), smoothProperArc Γ C arc →
      ∀ W : Set X, IsOpen W → range arc ⊆ W →
        ∃ e : I × Ioo (-1 : ℝ) 1 → X, IsOpenEmbedding e ∧ range e ⊆ W ∧
          ∀ t, e (t, ⟨0, by norm_num⟩) = arc t) :
    ∃ P : DiskClearingGeometry Γ C D,
      (∀ d, ∃ j, frontier (P.disk d) = range (a j)) ∧
      (∀ j ∈ remove, ∃ d, range (a j) ⊆ P.disk d) := by
  classical
  let J := {j : Fin m // j ∈ remove}
  let b := (Fintype.equivFin J).symm
  choose K hK hKReg hKFront hKArea using (fun d : Fin (Fintype.card J) =>
    disk (b d).val (b d).property)
  let A : Fin n ⊕ Fin m → Set X := Sum.elim (fun i => (f i).trace) (fun j => range (a j))
  have hFrontK (d : Fin (Fintype.card J)) : range (a (b d).val) ⊆ K d :=
    hKFront d ▸ frontier_subset_closure.trans (hK d).closure_eq.subset
  have hShell (d : Fin (Fintype.card J)) :
      ∃ U : Set X, IsOpen U ∧ K d ⊆ U ∧ IsPreconnected (U \ K d) ∧
        Disjoint (U \ K d) (frontier D) := by
    let j := (b d).val
    let s : Finset (Fin n ⊕ Fin m) := Finset.univ.erase (Sum.inr j)
    have hAComp : ∀ i ∈ s, IsCompact (A i) := by
      rintro (i | k) _
      · exact isCompact_range (f i).map.continuous
      · exact isCompact_range (a k).continuous
    have hAConn : ∀ i ∈ s, IsPreconnected (A i) := by
      rintro (i | k) _
      · exact isPreconnected_range (f i).map.continuous
      · exact isPreconnected_range (a k).continuous
    have hAvoid : ∀ i ∈ s, Disjoint (A i) (frontier (K d)) := by
      rintro (i | k) hi
      · rw [hKFront]
        exact hfa i j
      · rw [hKFront]
        exact haa (fun he => (Finset.mem_erase.mp hi).1 (congrArg Sum.inr he))
    obtain ⟨T, hT, hKT, hRest⟩ := exists_closed_outside_frontier_of_finite_components
      (K d) (hK d) s A hAComp hAConn hAvoid
    have hDsub : frontier D ⊆ K d ∪ T := by
      rw [hDF]
      rintro x (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact hRest (mem_iUnion₂.mpr ⟨Sum.inl i, by simp [s], hi⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
        by_cases hkj : k = j
        · subst k
          exact Or.inl (hFrontK d hk)
        · exact hRest (mem_iUnion₂.mpr ⟨Sum.inr k, by simp [s, hkj], hk⟩)
    have hKW : K d ⊆ Tᶜ := fun _ hx => Set.disjoint_left.mp hKT hx
    obtain ⟨e, he, heW, heZero⟩ :=
      neatTube (a j) (ha j) Tᶜ hT.isOpen_compl ((hFrontK d).trans hKW)
    obtain ⟨U, hU, hKU, hUW, hPre⟩ := exists_relative_disk_shell_from_arc_tube
      (a j) (K d) Tᶜ (hK d) (hKReg d) (hKFront d) hKW e he heW heZero
    refine ⟨U, hU, hKU, hPre, Set.disjoint_left.mpr ?_⟩
    rintro x ⟨hxU, hxK⟩ hxD
    exact (hDsub hxD).elim hxK (hUW hxU)
  choose U hU hKU hUConn hUFree using hShell
  let P : DiskClearingGeometry Γ C D := {
    count := Fintype.card J
    disk := K
    neighborhood := U
    chargedTrace := fun d => range (a (b d).val) ∩ relativeInterior Γ C
    closed_disk := hK
    open_neighborhood := hU
    disk_inside := hKU
    connected_shell := hUConn
    free_shell := hUFree
    measurable_trace := fun d =>
      (isCompact_range (a (b d).val).continuous).isClosed.measurableSet.inter
        (isOpen_interior.preimage continuous_subtype_val).measurableSet
    trace_in_frontier := fun d => inter_subset_inter_left _ (by
      rw [hDF]
      exact (subset_iUnion (fun j => range (a j)) (b d).val).trans subset_union_right)
    disjoint_traces := fun d e hde =>
      (haa (fun he => hde (b.injective (Subtype.ext he)))).mono
        inter_subset_left inter_subset_left
    disk_area_le := hKArea
  }
  refine ⟨P, fun d => ⟨(b d).val, hKFront d⟩, fun j hj => ⟨b.symm ⟨j, hj⟩, ?_⟩⟩
  simpa only [b.apply_symm_apply, P] using hFrontK (b.symm ⟨j, hj⟩)

/-- A finite family of actual disks whose relative frontiers are original
arcs leaves entire interface components. A prescribed property of all
surviving arcs therefore transfers to the reindexed finite interface. -/
theorem disk_clearing_surviving_interface {n m : ℕ}
    (f : Fin n → ClosedLoop X) (a : Fin m → C(I, X))
    (hf : ∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧
      (f i).trace ⊆ relativeInterior Γ C) (ha : ∀ j, smoothProperArc Γ C (a j))
    (hff : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (haa : Pairwise (fun i j => Disjoint (range (a i)) (range (a j))))
    (hfa : ∀ i j, Disjoint (f i).trace (range (a j)))
    {D E : Set X} (hDF : frontier D = (⋃ i, (f i).trace) ∪ ⋃ j, range (a j))
    (P : DiskClearingGeometry Γ C D)
    (hOwn : ∀ d, ∃ j, frontier (P.disk d) = range (a j))
    (hEF : frontier E = frontier D \ ⋃ d, P.disk d)
    (good : C(I, X) → Prop)
    (hGood : ∀ j, (∀ d, Disjoint (range (a j)) (P.disk d)) → good (a j)) :
    ∃ (n' m' : ℕ) (f' : Fin n' → ClosedLoop X) (a' : Fin m' → C(I, X)),
      (∀ i, (f' i).Simple ∧ smoothClosedLoop Γ C (f' i) ∧
        (f' i).trace ⊆ relativeInterior Γ C) ∧
      (∀ j, smoothProperArc Γ C (a' j) ∧ good (a' j)) ∧
      Pairwise (fun i j => Disjoint (f' i).trace (f' j).trace) ∧
      Pairwise (fun i j => Disjoint (range (a' i)) (range (a' j))) ∧
      (∀ i j, Disjoint (f' i).trace (range (a' j))) ∧
      frontier E = (⋃ i, (f' i).trace) ∪ ⋃ j, range (a' j) ∧
      (∀ x ∈ frontier E \ relativeInterior Γ C, ∃ j, x = a' j 0 ∨ x = a' j 1) := by
  classical
  let L := {i : Fin n // ∀ d, Disjoint (f i).trace (P.disk d)}
  let A := {j : Fin m // ∀ d, Disjoint (range (a j)) (P.disk d)}
  let l := (Fintype.equivFin L).symm
  let b := (Fintype.equivFin A).symm
  let f' (i : Fin (Fintype.card L)) := f (l i).val
  let a' (j : Fin (Fintype.card A)) := a (b j).val
  have hDisj {S : Set X} (x : X) (hS : x ∈ S) (hMiss : x ∉ ⋃ d, P.disk d)
      (hWhole : ∀ d, S ⊆ P.disk d ∨ Disjoint S (P.disk d)) :
      ∀ d, Disjoint S (P.disk d) := fun d => (hWhole d).resolve_left (fun h =>
        hMiss (mem_iUnion.mpr ⟨d, h hS⟩))
  have hLoops (i : Fin n) (d : Fin P.count) :
      (f i).trace ⊆ P.disk d ∨ Disjoint (f i).trace (P.disk d) := by
    obtain ⟨j, hj⟩ := hOwn d
    exact component_disjoint_or_inside_disk (isPreconnected_range (f i).map.continuous)
      (P.closed_disk d) (hj ▸ hfa i j)
  have hArcs (i : Fin m) (d : Fin P.count) :
      range (a i) ⊆ P.disk d ∨ Disjoint (range (a i)) (P.disk d) := by
    obtain ⟨j, hj⟩ := hOwn d
    by_cases hij : i = j
    · subst j
      exact Or.inl (hj.symm ▸ frontier_subset_closure.trans (P.closed_disk d).closure_eq.subset)
    · exact component_disjoint_or_inside_disk (isPreconnected_range (a i).continuous)
        (P.closed_disk d) (hj ▸ haa hij)
  have hNew : frontier E = (⋃ i, (f' i).trace) ∪ ⋃ j, range (a' j) := by
    rw [hEF, hDF]
    ext x
    constructor
    · rintro ⟨hx, hMiss⟩
      rcases hx with hx | hx
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        let k : L := ⟨i, hDisj x hi hMiss (hLoops i)⟩
        exact Or.inl (mem_iUnion.mpr ⟨l.symm k, by simpa only [f', l.apply_symm_apply]⟩)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        let k : A := ⟨j, hDisj x hj hMiss (hArcs j)⟩
        exact Or.inr (mem_iUnion.mpr ⟨b.symm k, by simpa only [a', b.apply_symm_apply]⟩)
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        refine ⟨Or.inl (mem_iUnion.mpr ⟨(l i).val, hi⟩), ?_⟩
        rintro hx
        obtain ⟨d, hd⟩ := mem_iUnion.mp hx
        exact Set.disjoint_left.mp ((l i).property d) hi hd
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        refine ⟨Or.inr (mem_iUnion.mpr ⟨(b j).val, hj⟩), ?_⟩
        rintro hx
        obtain ⟨d, hd⟩ := mem_iUnion.mp hx
        exact Set.disjoint_left.mp ((b j).property d) hj hd
  refine ⟨_, _, f', a', fun i => hf (l i).val,
    fun j => ⟨ha (b j).val, hGood (b j).val (b j).property⟩,
    fun _ _ h => hff (fun he => h (l.injective (Subtype.ext he))),
    fun _ _ h => haa (fun he => h (b.injective (Subtype.ext he))),
    fun i j => hfa (l i).val (b j).val, hNew, ?_⟩
  intro x hx
  have hFront := hx.1
  rw [hNew] at hFront
  rcases hFront with hi | hj
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hi
    exact (hx.2 ((hf (l i).val).2.2 hi)).elim
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hj
    refine ⟨j, ?_⟩
    by_cases h0 : t = 0
    · exact Or.inl (congrArg (a' j) h0)
    by_cases h1 : t = 1
    · exact Or.inr (congrArg (a' j) h1)
    exact (hx.2 ((ha (b j).val).2.2.2.1 t
      ⟨lt_of_le_of_ne t.property.1 (fun h => h0 h.symm),
        lt_of_le_of_ne t.property.2 h1⟩)).elim

/-- Local rounding data for a side with its frontier inside the
physical interior. The unpaid parts of the modified frontier lie on the
old frontier; the area changes are localized to the specified region. -/
structure InteriorCornerRoundingGeometry (D : Set X) (τ : ℝ) where
  rounded : Set X
  smooth_rounded : SmoothInternalCut Γ C rounded
  extraTrace : Set X
  changedRegion : Set X
  frontier_subset : frontier rounded ⊆ frontier D ∪ extraTrace
  change_subset : (rounded \ D) ∪ (D \ rounded) ⊆ changedRegion
  extra_length : ν extraTrace ≤ ENNReal.ofReal τ
  region_area : (μ).real changedRegion ≤ τ

/-- Local rounding uses only the newly inserted arcs and the region
where the side changes. -/
theorem interior_corner_rounding_geometry_execute [IsFiniteMeasure μ]
    {D : Set X} {τ : ℝ} (hτ : 0 ≤ τ) (hFin : ν (frontier D) ≠ ⊤)
    (P : InteriorCornerRoundingGeometry Γ C D τ) :
    SmoothInternalCut Γ C P.rounded ∧ relativeCutLength Γ C P.rounded ≠ ⊤ ∧
      (relativeCutLength Γ C P.rounded).toReal ≤ (ν (frontier D)).toReal + τ ∧
      |(μ).real P.rounded - (μ).real D| ≤ τ := by
  have hLen : relativeCutLength Γ C P.rounded ≤ ν (frontier D) + ENNReal.ofReal τ :=
    ((measure_mono (inter_subset_left.trans P.frontier_subset)).trans
      (measure_union_le _ _)).trans (add_le_add le_rfl P.extra_length)
  have hFin' : ν (frontier D) + ENNReal.ofReal τ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hFin, ENNReal.ofReal_ne_top⟩
  have hLen' := ENNReal.toReal_mono hFin' hLen
  rw [ENNReal.toReal_add hFin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hτ] at hLen'
  have h₁ : P.rounded ⊆ D ∪ P.changedRegion := by
    intro x hx
    by_cases h : x ∈ D
    · exact Or.inl h
    · exact Or.inr (P.change_subset (Or.inl ⟨hx, h⟩))
  have h₂ : D ⊆ P.rounded ∪ P.changedRegion := by
    intro x hx
    by_cases h : x ∈ P.rounded
    · exact Or.inl h
    · exact Or.inr (P.change_subset (Or.inr ⟨hx, h⟩))
  have hA₁ : (μ).real P.rounded ≤ (μ).real D + τ := by
    calc
      _ ≤ (μ).real (D ∪ P.changedRegion) := measureReal_mono h₁
      _ ≤ (μ).real D + (μ).real P.changedRegion := measureReal_union_le _ _
      _ ≤ _ := add_le_add le_rfl P.region_area
  have hA₂ : (μ).real D ≤ (μ).real P.rounded + τ := by
    calc
      _ ≤ (μ).real (P.rounded ∪ P.changedRegion) := measureReal_mono h₂
      _ ≤ (μ).real P.rounded + (μ).real P.changedRegion := measureReal_union_le _ _
      _ ≤ _ := add_le_add le_rfl P.region_area
  exact ⟨P.smooth_rounded, ne_top_of_le_ne_top hFin' hLen, hLen',
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

section ActualPiece

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "G" => pieceGroup Δ F z
local notation "Y" => pieceDomain Δ F z
local notation "Z" => Space G Y
local notation "area" => canonicalArea G Y
local notation "lengthMeasure" => (Measure.hausdorffMeasure 1 : Measure Z)
local notation "K" => ConnectedComponents (boundary G Y)
local notation "ell" => finiteCutBoundaryPeriod Δ F hs hd z hz

/-- Geometric data for assigning the thin collars of surviving arcs.
Each seam bound is for the corresponding actual circle, on the trace
opposite to the assigned side. No global length bound is a field. -/
structure CollarClosingGeometry (D : Set Z) (δ τ : ℝ) where
  arcCount : ℕ
  arc : Fin arcCount → C(I, Z)
  proper : ∀ i, smoothProperArc G Y (arc i)
  arc_frontier : ∀ i, range (arc i) ⊆ frontier D
  disjoint_arcs : Pairwise (fun i j => Disjoint (range (arc i)) (range (arc j)))
  arc_exit : ∀ i, ∃ t : I, cutClosingCollarWidth δ ≤ dist (arc i 0) (arc i t) ∧
    cutClosingCollarWidth δ ≤ dist (arc i t) (arc i 1)
  strip : K → Set Z
  fill : Finset K
  empty : Finset K
  separate : Disjoint fill empty
  used : ∀ [DecidableEq K], fill ∪ empty = properArcActiveCuffs G Y arc proper
  open_strip : ∀ k, IsOpen (strip k)
  disjoint_strips : Pairwise (fun i j => Disjoint (closure (strip i)) (closure (strip j)))
  cover : (frontier D \ relativeInterior G Y) ⊆ (⋃ k ∈ fill, strip k) ∪ ⋃ k ∈ empty, strip k
  internal_seam : ∀ k, k ∈ fill ∨ k ∈ empty → frontier (strip k) ⊆ relativeInterior G Y
  seamError : K → ℝ
  nonneg_error : ∀ k, 0 ≤ seamError k
  fill_seam : ∀ k ∈ fill,
    lengthMeasure (frontier (strip k) \ D) ≤ ENNReal.ofReal (ell k / 2 + seamError k)
  empty_seam : ∀ k ∈ empty,
    lengthMeasure (frontier (strip k) ∩ closure D) ≤ ENNReal.ofReal (ell k / 2 + seamError k)
  sum_error : ∀ [DecidableEq K], (∑ k ∈ fill ∪ empty, seamError k) ≤ τ
  sum_area : ∀ [DecidableEq K], (∑ k ∈ fill ∪ empty, (area).real (closure (strip k))) ≤ τ

/-- The specified geometric strips give a relatively open side with
internal frontier. The exact collar multiplier follows from counting
the distinct physical circles met by the surviving proper arcs. -/
theorem collar_closing_geometry_execute [IsFiniteMeasure area] {D : Set Z} {δ τ : ℝ}
    (hD : IsOpen D) (hL : relativeCutLength G Y D ≠ ⊤) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (hShort : ∀ k : K, ell k ≤ δ) (P : CollarClosingGeometry Δ F hs hd z hz D δ τ) :
    let E := assignedRelativeSide D P.strip P.fill P.empty
    IsOpen E ∧ frontier E ⊆ relativeInterior G Y ∧ lengthMeasure (frontier E) ≠ ⊤ ∧
      (lengthMeasure (frontier E)).toReal ≤
        cutClosingLengthFactor δ * (relativeCutLength G Y D).toReal + τ ∧
      |(area).real E - (area).real D| ≤ τ := by
  classical
  let E := assignedRelativeSide D P.strip P.fill P.empty
  let old := frontier D \ ((⋃ k ∈ P.fill, P.strip k) ∪ (⋃ k ∈ P.empty, P.strip k))
  let fillSeam k := frontier (P.strip k) \ D
  let emptySeam k := frontier (P.strip k) ∩ closure D
  have hOpen : IsOpen E := (hD.union (isOpen_iUnion (fun k =>
    isOpen_iUnion (fun _ => P.open_strip k)))).sdiff isClosed_closure
  have hOld : old ⊆ frontier D ∩ relativeInterior G Y := by
    intro x hx
    exact ⟨hx.1, by by_contra hn; exact hx.2 (P.cover ⟨hx.1, hn⟩)⟩
  have hInternal : frontier E ⊆ relativeInterior G Y := by
    intro x hx
    rcases (frontier_after_finite_strip_assignment_subset D P.strip P.fill P.empty
      hD P.open_strip P.separate P.disjoint_strips hx) with (ho | hf) | he
    · exact (hOld ho).2
    · obtain ⟨k, hk, h⟩ := mem_iUnion₂.mp hf
      exact P.internal_seam k (Or.inl hk) h.1
    · obtain ⟨k, hk, h⟩ := mem_iUnion₂.mp he
      exact P.internal_seam k (Or.inr hk) h.1
  have hBase : lengthMeasure (frontier E) ≤ lengthMeasure old +
      (∑ k ∈ P.fill, lengthMeasure (fillSeam k)) +
      (∑ k ∈ P.empty, lengthMeasure (emptySeam k)) :=
    measure_frontier_after_finite_strip_assignment_le lengthMeasure D P.strip P.fill P.empty
      hD P.open_strip P.separate P.disjoint_strips
  let α := δ / (2 * cutClosingCollarWidth δ)
  let L := (relativeCutLength G Y D).toReal
  have hCuffs : ∑ k ∈ P.fill ∪ P.empty, ell k / 2 ≤ α * L := by
    rw [P.used]
    exact finiteCut_active_cuff_half_total_le_of_arc_exits Δ F hs hd z hz δ hδ hShort
      D hL P.arc P.proper P.arc_frontier P.disjoint_arcs P.arc_exit
  have hSeam : (∑ k ∈ P.fill, lengthMeasure (fillSeam k)) +
      (∑ k ∈ P.empty, lengthMeasure (emptySeam k)) ≤ ENNReal.ofReal (α * L + τ) := by
    calc
      _ ≤ (∑ k ∈ P.fill, ENNReal.ofReal (ell k / 2 + P.seamError k)) +
          (∑ k ∈ P.empty, ENNReal.ofReal (ell k / 2 + P.seamError k)) :=
        add_le_add (Finset.sum_le_sum P.fill_seam) (Finset.sum_le_sum P.empty_seam)
      _ = ∑ k ∈ P.fill ∪ P.empty, ENNReal.ofReal (ell k / 2 + P.seamError k) :=
        (Finset.sum_union P.separate).symm
      _ = ENNReal.ofReal (∑ k ∈ P.fill ∪ P.empty, (ell k / 2 + P.seamError k)) :=
        (ENNReal.ofReal_sum_of_nonneg (fun k _ =>
          add_nonneg (div_nonneg (finiteCutBoundaryPeriod_pos Δ F hs hd z hz k).le zero_le_two)
            (P.nonneg_error k))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [Finset.sum_add_distrib]
        exact add_le_add hCuffs P.sum_error)
  have hFull : lengthMeasure (frontier E) ≤ relativeCutLength G Y D +
      ENNReal.ofReal (α * L + τ) := by
    rw [add_assoc] at hBase
    exact hBase.trans (add_le_add (measure_mono hOld) hSeam)
  have hSumFinite : relativeCutLength G Y D + ENNReal.ofReal (α * L + τ) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hL, ENNReal.ofReal_ne_top⟩
  have hReal := ENNReal.toReal_mono hSumFinite hFull
  have hw : 0 < cutClosingCollarWidth δ :=
    Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by positivity)))
  have hPos : 0 ≤ α * L + τ :=
    add_nonneg (mul_nonneg (div_nonneg hδ.le (by positivity)) ENNReal.toReal_nonneg) hτ
  rw [ENNReal.toReal_add hL ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hPos] at hReal
  refine ⟨hOpen, hInternal, ne_top_of_le_ne_top hSumFinite hFull, ?_, ?_⟩
  · calc
      _ ≤ L + (α * L + τ) := hReal
      _ = _ := by unfold cutClosingLengthFactor; dsimp [α]; ring
  · have hA := area_change_after_finite_strip_assignment area D P.strip P.fill P.empty
    exact hA.trans (by rw [← Finset.sum_union P.separate]; exact P.sum_area)

/-- Execute the documented disk, strip and local corner operations on
one original smooth relative cut. The two Step 2 errors share half of
the arbitrary positive tolerance with the strip and corner operations. -/
theorem finiteCut_close_relative_cut_from_geometric_execution
    (hf : OrbitSurface.area Δ univ ≠ ⊤) {δ ε : ℝ}
    (hδ : 0 < δ) (hShort : ∀ k : K, ell k ≤ δ) (hε : 0 < ε)
    {D : Set Z} (hD : SmoothRelativeCut G Y D) (hL : relativeCutLength G Y D ≠ ⊤)
    (P : DiskClearingGeometry G Y D)
    (hGeometry : ∀ D₁ : Set Z, IsOpen D₁ → interior (closure D₁) = D₁ →
      frontier D₁ = frontier D \ (⋃ i, P.disk i) →
      ∃ Q : CollarClosingGeometry Δ F hs hd z hz D₁ δ (ε / 2),
        Nonempty (InteriorCornerRoundingGeometry G Y
          (assignedRelativeSide D₁ Q.strip Q.fill Q.empty) (ε / 2))) :
    ∃ E : Set Z, SmoothInternalCut G Y E ∧ relativeCutLength G Y E ≠ ⊤ ∧
      (relativeCutLength G Y E).toReal ≤
        cutClosingLengthFactor δ * (relativeCutLength G Y D).toReal + ε ∧
      smallerSideArea G Y D - 2 * (relativeCutLength G Y D).toReal - ε ≤
        smallerSideArea G Y E := by
  let _ : IsFiniteMeasure area :=
    ⟨lt_of_le_of_lt (canonicalArea_le_ambient Δ F z hz) (lt_top_iff_ne_top.mpr hf)⟩
  obtain ⟨D₁, hD₁, hReg₁, hFront, hLen₁, hArea₁⟩ :=
    disk_clearing_geometry_execute G Y hD.1 hD.2.1 hL P
  obtain ⟨Q, ⟨R⟩⟩ := hGeometry D₁ hD₁ hReg₁ hFront
  let D₂ := assignedRelativeSide D₁ Q.strip Q.fill Q.empty
  have hL₁ := ne_top_of_le_ne_top hL hLen₁
  have hτ : 0 ≤ ε / 2 := by positivity
  obtain ⟨_hD₂, _hInt, hL₂, hLen₂, hArea₂⟩ :=
    collar_closing_geometry_execute Δ F hs hd z hz hD₁ hL₁ hδ hτ hShort Q
  obtain ⟨hSmooth, hFin, hLen₃, hArea₃⟩ :=
    interior_corner_rounding_geometry_execute G Y hτ hL₂ R
  refine ⟨R.rounded, hSmooth, hFin, ?_, ?_⟩
  · have hw : 0 < cutClosingCollarWidth δ :=
      Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by positivity)))
    have hFactor : 0 ≤ cutClosingLengthFactor δ := by
      unfold cutClosingLengthFactor
      positivity
    have hCoeff := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hL hLen₁) hFactor
    linarith only [hLen₂, hLen₃, hCoeff]
  · have hArea : |(area).real R.rounded - (area).real D| ≤
        2 * (relativeCutLength G Y D).toReal + ε := by
      calc
        _ ≤ |(area).real R.rounded - (area).real D₂| +
            (|(area).real D₂ - (area).real D₁| + |(area).real D₁ - (area).real D|) :=
          (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
        _ ≤ ε / 2 + (ε / 2 + 2 * (relativeCutLength G Y D).toReal) :=
          add_le_add hArea₃ (add_le_add hArea₂ hArea₁)
        _ = _ := by ring
    simpa only [smallerSideArea, sub_add_eq_sub_sub] using
      smaller_side_area_after_transport (total := (area).real univ) hArea

/-- The local disks, strip assignments, and corner roundings needed to run
the closing surgery on every actual smooth relative cut. -/
def RelativeCutClosingExecutionInput (δ : ℝ) : Prop :=
    ∀ (_ : 0 < δ) (_ : ∀ k : K, ell k ≤ δ) (D : Set Z),
      SmoothRelativeCut G Y D → relativeCutLength G Y D ≠ ⊤ →
      ∀ ε : ℝ, 0 < ε → ∃ P : DiskClearingGeometry G Y D,
        ∀ D₁ : Set Z, IsOpen D₁ → interior (closure D₁) = D₁ →
          frontier D₁ = frontier D \ (⋃ i, P.disk i) →
          ∃ Q : CollarClosingGeometry Δ F hs hd z hz D₁ δ (ε / 2),
            Nonempty (InteriorCornerRoundingGeometry G Y
              (assignedRelativeSide D₁ Q.strip Q.fill Q.empty) (ε / 2))

/-- The local geometric executions give the paper's global closing bounds. -/
theorem relativeCutClosingTarget_of_geometric_execution
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (δ : ℝ)
    (execute : RelativeCutClosingExecutionInput Δ F hs hd z hz δ) :
    RelativeCutClosingTarget Δ hf F hs hd z hz δ := by
  intro hδ hShort D hD hL ε hε
  obtain ⟨P, hGeometry⟩ := execute hδ hShort D hD hL ε hε
  exact finiteCut_close_relative_cut_from_geometric_execution Δ F hs hd z hz hf
    hδ hShort hε hD hL P hGeometry

end ActualPiece

end WP.Spectral.RelativeGeodesic
