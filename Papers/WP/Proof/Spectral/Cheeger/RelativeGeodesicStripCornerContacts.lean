import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicBorderClosing
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCornerSmoothing

/-! The finite corner set and regular-open property of the assigned physical
strips in the relative closing construction. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Metric Filter MeasureTheory _root_.Topology
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.V5.Stage1.FermiCollar WP.V5.Spectral.CollarInflation

private theorem frontier_continuous_sublevel_subset {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) (r : ℝ) :
    frontier {x | f x < r} ⊆ {x | f x = r} := by
  have hOpen : IsOpen {x | f x < r} := isOpen_lt hf continuous_const
  have hClosure : closure {x | f x < r} ⊆ {x | f x ≤ r} :=
    closure_minimal (fun x (hx : f x < r) => show f x ≤ r from hx.le)
      (isClosed_le hf continuous_const)
  intro x hx
  rw [frontier, hOpen.interior_eq] at hx
  exact le_antisymm (hClosure hx.1) (not_lt.mp hx.2)

private theorem regularOpen_finite_disjoint_union {X ι : Type*} [TopologicalSpace X]
    (V : ι → Set X) (P : Finset ι) (ho : ∀ k ∈ P, IsOpen (V k))
    (hr : ∀ k ∈ P, interior (closure (V k)) = V k)
    (hd : Pairwise (fun i j => Disjoint (closure (V i)) (closure (V j)))) :
    interior (closure (⋃ i ∈ P, V i)) = ⋃ i ∈ P, V i := by
  classical
  have hOpen : IsOpen (⋃ i ∈ P, V i) :=
    isOpen_biUnion fun i hi => ho i hi
  apply Subset.antisymm _ (interior_maximal subset_closure hOpen)
  rw [P.closure_biUnion]
  intro x hx
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (interior_subset hx)
  let W := (⋃ j ∈ P.erase k, closure (V j))ᶜ
  have hW : IsOpen W := by
    change IsOpen ((⋃ j ∈ P.erase k, closure (V j))ᶜ)
    rw [← (P.erase k).closure_biUnion]
    exact isClosed_closure.isOpen_compl
  have hxW : x ∈ W := by
    intro h
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp h
    exact Set.disjoint_left.mp (hd (Finset.ne_of_mem_erase hj)) hxj hxk
  have hSub : interior (⋃ i ∈ P, closure (V i)) ∩ W ⊆ closure (V k) := by
    rintro y ⟨hy, hyW⟩
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (interior_subset hy)
    by_cases e : j = k
    · simpa only [e] using hyj
    · exact False.elim (hyW (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨e, hj⟩, hyj⟩))
  have hInt := interior_maximal hSub (isOpen_interior.inter hW)
  exact mem_iUnion₂.mpr ⟨k, hk, hr k hk ▸ hInt ⟨hx, hxW⟩⟩

private theorem sdiff_regularOpen_defect_subset {X : Type*} [TopologicalSpace X]
    {D U W : Set X} (hD : IsOpen D) (hU : IsOpen U) (hW : IsOpen W)
    (hDreg : interior (closure D) = D) (hUreg : interior (closure U) = U) :
    interior (closure ((D ∪ U) \ closure W)) \ ((D ∪ U) \ closure W) ⊆
      frontier D ∩ frontier U := by
  have hWCl : closure (interior (closure W)) = closure W :=
    Subset.antisymm (closure_minimal interior_subset isClosed_closure)
      (closure_mono (interior_maximal subset_closure hW))
  have hWreg : interior (closure ((closure W)ᶜ)) = (closure W)ᶜ := by
    rw [closure_compl, interior_compl, hWCl]
  rintro x ⟨hx, hNot⟩
  have hxW : x ∈ (closure W)ᶜ := hWreg ▸
    interior_mono (closure_mono (fun _ hy => hy.2)) hx
  have hxDU : x ∉ D ∪ U := fun h => hNot ⟨h, hxW⟩
  have hxu : x ∈ interior (closure (D ∪ U)) :=
    interior_mono (closure_mono (fun _ hy => hy.1)) hx
  have hHelper {A B : Set X} (h : interior (closure A) = A)
      (hx' : x ∈ interior (closure (A ∪ B))) (hxA : x ∉ A) :
      x ∈ closure B := by
    by_contra hxB
    have hSub : interior (closure (A ∪ B)) ∩ (closure B)ᶜ ⊆ closure A := by
      rintro y ⟨hy, hyB⟩
      have hl := interior_subset hy
      rw [closure_union] at hl
      exact hl.resolve_right hyB
    exact hxA (h ▸ interior_maximal hSub
      (isOpen_interior.inter isClosed_closure.isOpen_compl) ⟨hx', hxB⟩)
  rw [frontier, frontier, hD.interior_eq, hU.interior_eq]
  exact ⟨⟨hHelper hUreg (by simpa only [union_comm] using hxu) (hxDU ∘ Or.inr),
    hxDU ∘ Or.inl⟩, ⟨hHelper hDreg hxu (hxDU ∘ Or.inl), hxDU ∘ Or.inr⟩⟩

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "Y" => pieceDomain Δ F z
local notation "X" => Space Γ Y
local notation "K" => ConnectedComponents (boundary Γ Y)
local notation "ell" k:max => finiteCutBoundaryPeriod Δ F hs hd z hz k
local notation "width" k:max => Real.arsinh (1 / Real.sinh (ell k / 2))
local notation "cuff" k:max => closingCuff Δ F hs hd z hz k

/-- The old-interface contacts with the actual active metric strips are finite. -/
theorem finiteCut_strip_corner_contacts_finite {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε)
    (hQ : RegularClosingStrips Δ F hs hd z hz Q R) :
    (frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
      ⋃ k ∈ Q.empty, frontier (Q.strip k))).Finite := by
  classical
  let active := Q.fill ∪ Q.empty
  have hContact (k : active) : (frontier E ∩ frontier (Q.strip k.val)).Finite := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hMetric⟩ := hQ.2
    obtain ⟨r, _, _, _, hStrip, hFinite, _⟩ :=
      hMetric k.val (Finset.mem_union.mp k.property)
    have hd : Continuous (fun x : X => infDist x.val (cuff k.val)) :=
      (continuous_infDist_pt (s := cuff k.val)).comp continuous_subtype_val
    refine hFinite.subset fun x hx => ⟨hx.1, frontier_continuous_sublevel_subset hd r ?_⟩
    rw [← hStrip]
    exact hx.2
  refine (Set.finite_iUnion hContact).subset ?_
  rintro x ⟨hx, hStrip | hStrip⟩
  · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hStrip
    exact mem_iUnion.mpr ⟨⟨k, Finset.mem_union.mpr (Or.inl hk)⟩, hx, hxk⟩
  · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hStrip
    exact mem_iUnion.mpr ⟨⟨k, Finset.mem_union.mpr (Or.inr hk)⟩, hx, hxk⟩

/-- The finite physical seam contacts have pairwise disjoint open
neighborhoods wholly contained in the same cut interior. A corner chart
at each contact can therefore be shrunk independently. -/
theorem finiteCut_strip_corner_contact_neighborhoods {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε)
    (hQ : RegularClosingStrips Δ F hs hd z hz Q R) :
    let S := frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
      ⋃ k ∈ Q.empty, frontier (Q.strip k))
    ∃ W : X → Set X,
      (∀ x ∈ S, IsOpen (W x) ∧ x ∈ W x ∧ W x ⊆ relativeInterior Γ Y) ∧
      S.PairwiseDisjoint W := by
  let S := frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
    ⋃ k ∈ Q.empty, frontier (Q.strip k))
  have hFinite : S.Finite := finiteCut_strip_corner_contacts_finite Δ F hs hd z hz Q hQ
  have hInside : S ⊆ relativeInterior Γ Y := by
    intro x hx
    rcases hx.2 with hx | hx
    · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hx
      exact Q.internal_seam k (Or.inl hk) hx
    · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hx
      exact Q.internal_seam k (Or.inr hk) hx
  obtain ⟨U, hU, hDisjoint⟩ := hFinite.t2_separation
  have hOpen : IsOpen (relativeInterior Γ Y) := isOpen_interior.preimage continuous_subtype_val
  refine ⟨fun x => U x ∩ relativeInterior Γ Y, ?_, ?_⟩
  · exact fun x hx => ⟨(hU x).2.inter hOpen, ⟨(hU x).1, hInside hx⟩, inter_subset_right⟩
  · intro x hx y hy hxy
    exact (hDisjoint hx hy hxy).mono inter_subset_left inter_subset_left

/-- At the seam of a genuine strip an inward radial displacement in either
direction stays in the physical piece. The strip is therefore regular open. -/
theorem finiteCut_metric_strip_regularOpen (k : K) {r : ℝ} (hr : 0 < r)
    (hrw : r < width k) (hInternal : frontier {x : X | infDist x.val (cuff k) < r} ⊆
      relativeInterior Γ Y) :
    interior (closure {x : X | infDist x.val (cuff k) < r}) =
      {x : X | infDist x.val (cuff k) < r} := by
  let V : Set X := {x | infDist x.val (cuff k) < r}
  let d (x : X) := infDist x.val (cuff k)
  have hdC : Continuous d := (continuous_infDist_pt (s := cuff k)).comp continuous_subtype_val
  have hv : IsOpen V := isOpen_lt hdC continuous_const
  have hCl : closure V ⊆ {x | d x ≤ r} :=
    closure_minimal (fun x (hx : d x < r) => show d x ≤ r from hx.le)
      (isClosed_le hdC continuous_const)
  change interior (closure V) = V
  apply Subset.antisymm _ (interior_maximal subset_closure hv)
  intro x hx
  by_contra hNot
  have hxFront : x ∈ frontier V := ⟨interior_subset hx, hv.interior_eq.symm ▸ hNot⟩
  have hLevel : d x = r := frontier_continuous_sublevel_subset hdC r hxFront
  have hxInternal := hInternal hxFront
  let i := boundaryComponentLift Δ F hs hd z hz k
  let e := actualCutLiftFermiChart Δ i.val.1.val i.val.2
  let π := OrbitSurface.projection Γ
  have hTube : x.val ∈ π '' (e.symm '' {p : ℝ × ℝ | |p.1| < width k}) := by
    change x.val ∈ OrbitSurface.projection Γ '' _
    rw [actual_child_lift_tube_image Δ F z i.val.1.val i.val.2 (width k)]
    change d x < width k
    rwa [hLevel]
  obtain ⟨_, ⟨p, hp, rfl⟩, hpx⟩ := hTube
  have hpRadial : |p.1| = r := by
    rw [← hLevel]
    change |p.1| = infDist x.val (cuff k)
    rw [← hpx]
    exact (finiteCut_cuff_distance_eq_radial Δ F hs hd z hz k p hp).symm
  obtain ⟨U, hOpenU, hEqU⟩ := isOpen_induced_iff (f := (Subtype.val : X → OrbitSurface Γ))
    |>.mp (isOpen_interior (s := closure V))
  have hpU : π (e.symm p) ∈ U := by
    rw [hpx]
    exact (show x ∈ Subtype.val ⁻¹' U from by rwa [hEqU])
  have hpY : π (e.symm p) ∈ interior (imageDomain Γ Y) := by
    rw [hpx]
    exact hxInternal
  let f (t : ℝ) := π (e.symm ((1 + t) * p.1, p.2))
  have hf : Continuous f := (OrbitSurface.continuous_projection Γ).comp
    (e.symm.continuous.comp (((continuous_const.add continuous_id).mul continuous_const).prodMk
      continuous_const))
  have hf0 : f 0 = π (e.symm p) := by simp [f]
  have hLocal : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ U ∩ interior (imageDomain Γ Y) :=
    hf.continuousAt ((hOpenU.inter isOpen_interior).mem_nhds (hf0.symm ▸ ⟨hpU, hpY⟩))
  have hRadContinuous : Continuous (fun t : ℝ => (1 + t) * p.1) :=
    (continuous_const.add continuous_id).mul continuous_const
  have hWidth : ∀ᶠ t in 𝓝 (0 : ℝ), |(1 + t) * p.1| < width k :=
    hRadContinuous.abs.continuousAt.eventually_lt_const
      (by
        change |(1 + (0 : ℝ)) * p.1| < width k
        simpa only [add_zero, one_mul] using (show |p.1| < width k from hp))
  have hPos : ∃ t > (0 : ℝ), f t ∈ U ∩ interior (imageDomain Γ Y) ∧
      |(1 + t) * p.1| < width k := by
    have hE := (hLocal.and hWidth).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have htPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨t, ht, hLocalT, hWidthT⟩ := (htPos.and hE).exists
    exact ⟨t, ht, hLocalT, hWidthT⟩
  obtain ⟨t, ht, hNear, hValid⟩ := hPos
  let y : X := ⟨f t, interior_subset hNear.2⟩
  have hy : y ∈ interior (closure V) := by
    rw [← hEqU]
    exact hNear.1
  have hyRadial : d y = |(1 + t) * p.1| :=
    finiteCut_cuff_distance_eq_radial Δ F hs hd z hz k ((1 + t) * p.1, p.2) hValid
  have hyLe : d y ≤ r := hCl (interior_subset hy)
  rw [hyRadial, abs_mul, abs_of_pos (by linarith : 0 < 1 + t), hpRadial] at hyLe
  nlinarith [mul_pos ht hr]

/-- Regularizing the assigned physical side adds at most finitely many actual
contacts. Its closure consequently has the same compact support and its
frontier is contained in the original assigned frontier. -/
theorem finiteCut_assigned_side_regularize_with_contacts {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε)
    (hE : SmoothRelativeCut Γ Y E) (hQ : RegularClosingStrips Δ F hs hd z hz Q R) :
    let D := assignedRelativeSide E Q.strip Q.fill Q.empty
    let U := interior (closure D)
    IsOpen U ∧ interior (closure U) = U ∧ D ⊆ U ∧
      (U \ D).Finite ∧ frontier U ⊆ frontier D ∧ IsCompact (frontier U) ∧
      U \ D ⊆ frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
        ⋃ k ∈ Q.empty, frontier (Q.strip k)) := by
  classical
  let P := ⋃ k ∈ Q.fill, Q.strip k
  let N := ⋃ k ∈ Q.empty, Q.strip k
  let D := assignedRelativeSide E Q.strip Q.fill Q.empty
  let U := interior (closure D)
  have hP : IsOpen P := isOpen_biUnion fun k _ => Q.open_strip k
  have hN : IsOpen N := isOpen_biUnion fun k _ => Q.open_strip k
  have hD : IsOpen D := (hE.1.union hP).sdiff isClosed_closure
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hMetric⟩ := hQ.2
  have hPR : interior (closure P) = P := by
    apply regularOpen_finite_disjoint_union Q.strip Q.fill (fun k _ => Q.open_strip k) _
      Q.disjoint_strips
    intro k hk
    obtain ⟨r, hr, hrw, _, hStrip, _⟩ := hMetric k (Or.inl hk)
    rw [hStrip]
    apply finiteCut_metric_strip_regularOpen Δ F hs hd z hz k hr hrw
    simpa only [← hStrip] using Q.internal_seam k (Or.inl hk)
  have hSub : D ⊆ U := interior_maximal subset_closure hD
  have hCl : closure U = closure D :=
    Subset.antisymm (closure_minimal interior_subset isClosed_closure) (closure_mono hSub)
  have hFront : frontier U ⊆ frontier D := by
    rw [frontier, frontier, hCl, isOpen_interior.interior_eq, hD.interior_eq]
    exact sdiff_subset_sdiff_right hSub
  have hContacts : U \ D ⊆ frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪
        ⋃ k ∈ Q.empty, frontier (Q.strip k)) := by
    intro x hx
    obtain ⟨hxE, hxP⟩ := sdiff_regularOpen_defect_subset hE.1 hP hN hE.2.1 hPR hx
    exact ⟨hxE, Or.inl (Q.fill.frontier_biUnion_subset Q.strip hxP)⟩
  exact ⟨isOpen_interior, congrArg interior hCl, hSub,
    (finiteCut_strip_corner_contacts_finite Δ F hs hd z hz Q hQ).subset hContacts,
    hFront, hQ.1.of_isClosed_subset isClosed_frontier hFront, hContacts⟩

/-- Regularizing the assigned physical side adds at most finitely many actual
contacts. Its closure consequently has the same compact support and its
frontier is contained in the original assigned frontier. -/
theorem finiteCut_assigned_side_regularize {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε)
    (hE : SmoothRelativeCut Γ Y E) (hQ : RegularClosingStrips Δ F hs hd z hz Q R) :
    let D := assignedRelativeSide E Q.strip Q.fill Q.empty
    let U := interior (closure D)
    IsOpen U ∧ interior (closure U) = U ∧ D ⊆ U ∧
      (U \ D).Finite ∧ frontier U ⊆ frontier D ∧ IsCompact (frontier U) := by
  obtain ⟨hOpen, hReg, hSub, hFinite, hFront, hCompact, _⟩ :=
    finiteCut_assigned_side_regularize_with_contacts Δ F hs hd z hz Q hE hQ
  exact ⟨hOpen, hReg, hSub, hFinite, hFront, hCompact⟩

private theorem finiteCut_canonicalArea_singleton_zero (x : X) :
    canonicalArea Γ Y {x} = 0 := by
  obtain ⟨p, hp⟩ := OrbitSurface.projection_surjective Γ x.val
  calc
    _ = OrbitSurface.area Γ (OrbitSurface.projection Γ '' {p}) := by
      rw [canonicalArea_apply Γ Y (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z),
        image_singleton, image_singleton, hp]
    _ = (volume : Measure ℍ) {p} :=
      OrbitSurface.area_image Γ (measurableSet_singleton p) (Set.injOn_singleton _ _)
    _ = 0 := by
      rw [UpperHalfPlane.volume_eq_lintegral, image_singleton]
      exact setLIntegral_measure_zero _ _ (measure_singleton _)

/-- Any rounding of the regularized side gives a rounding of the original
physical assignment with exactly the same length and area budgets. -/
def finiteCut_rounding_of_regularized_side {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε)
    (hE : SmoothRelativeCut Γ Y E) (hQ : RegularClosingStrips Δ F hs hd z hz Q R)
    (P : InteriorCornerRoundingGeometry Γ Y
      (interior (closure (assignedRelativeSide E Q.strip Q.fill Q.empty))) ε) :
    InteriorCornerRoundingGeometry Γ Y (assignedRelativeSide E Q.strip Q.fill Q.empty) ε := by
  let D := assignedRelativeSide E Q.strip Q.fill Q.empty
  let U := interior (closure D)
  have ⟨_, _, hSub, hFinite, hFront, _⟩ :=
    finiteCut_assigned_side_regularize Δ F hs hd z hz Q hE hQ
  let μ := canonicalArea Γ Y
  haveI : NullSingletonClass μ := ⟨finiteCut_canonicalArea_singleton_zero Δ F z⟩
  have hNull : μ (U \ D) = 0 := hFinite.measure_zero μ
  have hArea : μ (P.changedRegion ∪ (U \ D)) = μ P.changedRegion :=
    le_antisymm
      (by simpa only [hNull, add_zero] using (measure_union_le (μ := μ) P.changedRegion (U \ D)))
      (measure_mono subset_union_left)
  refine ⟨P.rounded, P.smooth_rounded, P.extraTrace, P.changedRegion ∪ (U \ D),
    P.frontier_subset.trans (union_subset_union_left _ hFront), ?_, P.extra_length, ?_⟩
  · rintro x (hx | hx)
    · by_cases hxU : x ∈ U
      · exact Or.inr ⟨hxU, hx.2⟩
      · exact Or.inl (P.change_subset (Or.inl ⟨hx.1, hxU⟩))
    · exact Or.inl (P.change_subset (Or.inr ⟨hSub hx.1, hx.2⟩))
  · show μ.real (P.changedRegion ∪ (U \ D)) ≤ ε
    rw [Measure.real, hArea]
    exact P.region_area


/-- Rounding a disjoint family of interior charts on the original assigned
side leaves an internal compact frontier and preserves the rounding budgets.
The charts describe the regularized side, so the finite added contact set
costs no area on the physical cut. -/
theorem finiteCut_round_assigned_side_in_corner_charts_with_support
    [IsFiniteMeasure (canonicalArea Γ Y)] {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε)
    (hE : SmoothRelativeCut Γ Y E) (hQ : RegularClosingStrips Δ F hs hd z hz Q R)
    {n : ℕ} (chart : Fin n → ℝ × ℝ → X) (above : Fin n → Bool)
    (hChart : ∀ i, IsOpenEmbedding (chart i))
    (hInside : ∀ i, range (chart i) ⊆ relativeInterior Γ Y)
    (hDisjoint : Pairwise (fun i j => Disjoint (range (chart i)) (range (chart j))))
    (hCorner : ∀ i, chart i ⁻¹' interior (closure (assignedRelativeSide E Q.strip Q.fill Q.empty)) =
      cornerSide (above i) abs)
    (lip : Fin n → ℝ≥0) (hLip : ∀ i, LipschitzOnWith (lip i) (chart i) (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hε : 0 < ε) :
    let D := assignedRelativeSide E Q.strip Q.fill Q.empty
    ∃ A extra changed : Set X,
      IsOpen A ∧ interior (closure A) = A ∧ IsCompact (frontier A) ∧
      frontier A ⊆ relativeInterior Γ Y ∧
      (∀ i, ∃ t > 0, chart i ⁻¹' A = cornerSide (above i) (roundedCorner t)) ∧
      frontier A ⊆ frontier D ∪ extra ∧
      (A \ D) ∪ (D \ A) ⊆ changed ∧
      (Measure.hausdorffMeasure 1 : Measure X) extra ≤ ENNReal.ofReal ε ∧
      (canonicalArea Γ Y).real changed ≤ ε ∧ IsClosed changed ∧
      changed ⊆ (⋃ i, range (chart i)) ∪
        (frontier E ∩ ((⋃ k ∈ Q.fill, frontier (Q.strip k)) ∪ ⋃ k ∈ Q.empty, frontier (Q.strip k))) := by
  let D := assignedRelativeSide E Q.strip Q.fill Q.empty
  let U := interior (closure D)
  let μ := canonicalArea Γ Y
  have ⟨hOpen, hReg, hDU, hFinite, hUDfront, hCompact, hDefect⟩ :=
    finiteCut_assigned_side_regularize_with_contacts Δ F hs hd z hz Q hE hQ
  have hDfront : frontier D ⊆ relativeInterior Γ Y := by
    intro x hx
    rcases frontier_after_finite_strip_assignment_subset E Q.strip Q.fill Q.empty
        hE.1 Q.open_strip Q.separate Q.disjoint_strips hx with (hx | hx) | hx
    · by_contra h
      exact hx.2 (Q.cover ⟨hx.1, h⟩)
    · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hx
      exact Q.internal_seam k (Or.inl hk) hx.1
    · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp hx
      exact Q.internal_seam k (Or.inr hk) hx.1
  obtain ⟨A, L, B, hA, hAR, hLocal, hFront, hDiff, hB, hRange, hL, hLength, hArea⟩ :=
    round_finite_corners_in_open_charts μ hOpen hReg chart above hChart hDisjoint hCorner
      lip hLip (fun i => finiteCut_canonicalArea_singleton_zero Δ F z (chart i (0, 0))) hε
  have hAB : A ⊆ U ∪ B := by
    intro x hx
    by_cases h : x ∈ U
    · exact Or.inl h
    · exact Or.inr (hDiff (Or.inl ⟨hx, h⟩))
  have hClosedFront : IsCompact (frontier A) :=
    (hCompact.union hL).of_isClosed_subset isClosed_frontier hFront
  have hInsideFront : frontier A ⊆ relativeInterior Γ Y := by
    intro x hx
    by_cases h : x ∈ B
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hRange h)
      exact hInside i hi
    · have hCl := closure_mono hAB hx.1
      rw [closure_union, hB.closure_eq] at hCl
      have hU : x ∉ U := fun hu => h (hDiff (Or.inr ⟨hu, hA.interior_eq ▸ hx.2⟩))
      exact hDfront (hUDfront ⟨hCl.resolve_right h, hOpen.interior_eq.symm ▸ hU⟩)
  haveI : NullSingletonClass μ := ⟨finiteCut_canonicalArea_singleton_zero Δ F z⟩
  have hNull : μ (U \ D) = 0 := hFinite.measure_zero μ
  refine ⟨A, L, B ∪ (U \ D), hA, hAR, hClosedFront, hInsideFront, hLocal,
    hFront.trans (union_subset_union_left _ hUDfront), ?_, hLength, ?_,
    hB.union hFinite.isClosed, union_subset_union hRange hDefect⟩
  · rintro x (hx | hx)
    · by_cases h : x ∈ U
      · exact Or.inr ⟨h, hx.2⟩
      · exact Or.inl (hDiff (Or.inl ⟨hx.1, h⟩))
    · exact Or.inl (hDiff (Or.inr ⟨hDU hx.1, hx.2⟩))
  · have hMeasure : μ (B ∪ (U \ D)) = μ B := le_antisymm
      (by simpa only [hNull, add_zero] using (measure_union_le (μ := μ) B (U \ D)))
      (measure_mono subset_union_left)
    change μ.real (B ∪ (U \ D)) ≤ ε
    rw [Measure.real, hMeasure]
    exact hArea

/-- Rounding a disjoint family of interior charts on the original assigned
side leaves an internal compact frontier and preserves the rounding budgets.
The charts describe the regularized side, so the finite added contact set
costs no area on the physical cut. -/
theorem finiteCut_round_assigned_side_in_corner_charts
    [IsFiniteMeasure (canonicalArea Γ Y)] {δ ε R : ℝ} {E : Set X}
    (Q : CollarClosingGeometry Δ F hs hd z hz E δ ε)
    (hE : SmoothRelativeCut Γ Y E) (hQ : RegularClosingStrips Δ F hs hd z hz Q R)
    {n : ℕ} (chart : Fin n → ℝ × ℝ → X) (above : Fin n → Bool)
    (hChart : ∀ i, IsOpenEmbedding (chart i))
    (hInside : ∀ i, range (chart i) ⊆ relativeInterior Γ Y)
    (hDisjoint : Pairwise (fun i j => Disjoint (range (chart i)) (range (chart j))))
    (hCorner : ∀ i, chart i ⁻¹' interior (closure (assignedRelativeSide E Q.strip Q.fill Q.empty)) =
      cornerSide (above i) abs)
    (lip : Fin n → ℝ≥0) (hLip : ∀ i, LipschitzOnWith (lip i) (chart i) (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hε : 0 < ε) :
    let D := assignedRelativeSide E Q.strip Q.fill Q.empty
    ∃ A extra changed : Set X,
      IsOpen A ∧ interior (closure A) = A ∧ IsCompact (frontier A) ∧
      frontier A ⊆ relativeInterior Γ Y ∧
      (∀ i, ∃ t > 0, chart i ⁻¹' A = cornerSide (above i) (roundedCorner t)) ∧
      frontier A ⊆ frontier D ∪ extra ∧
      (A \ D) ∪ (D \ A) ⊆ changed ∧
      (Measure.hausdorffMeasure 1 : Measure X) extra ≤ ENNReal.ofReal ε ∧
      (canonicalArea Γ Y).real changed ≤ ε := by
  obtain ⟨A, extra, changed, hOpen, hReg, hCompact, hInside, hLocal, hFront, hDiff,
    hLength, hArea, _, _⟩ :=
    finiteCut_round_assigned_side_in_corner_charts_with_support
      Δ F hs hd z hz Q hE hQ chart above hChart hInside hDisjoint hCorner lip hLip hε
  exact ⟨A, extra, changed, hOpen, hReg, hCompact, hInside, hLocal, hFront, hDiff, hLength, hArea⟩

end WP.Spectral.RelativeGeodesic
