import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainRegularSlices

/-! Connected domains give the same Dirichlet perimeter infimum on the
original compact core. The perimeter is the original Hausdorff measure. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace WP.V5.Stage1.DenseCuspZero

open Set Filter MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Local.ConformalWitness.AnchoredHull
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "Q" => OrbitSurface Γ
local notation "π" => OrbitSurface.projection Γ
local notation "μ" => OrbitSurface.area Γ
local notation "ν" => (Measure.hausdorffMeasure 1 : Measure Q)

/-- The smaller-ratio connected domain can be taken to be an actual
component of the original smooth precompact domain. -/
theorem original_smooth_domain_connected_perimeter_ratio
    (D : Set Q) (hD : IsOpen D) (hne : D.Nonempty) (hK : IsCompact (closure D))
    (hSmooth : HasNativeSmoothBoundary Γ D) :
    ∃ x ∈ D, let C := connectedComponentIn D x
      IsOpen C ∧ IsConnected C ∧ closure C ⊆ closure D ∧ HasNativeSmoothBoundary Γ C ∧
      ν (frontier C) / μ C ≤ ν (frontier D) / μ D := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Q :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let F (x : D) := connectedComponentIn D x.val
  let S : Set (Set Q) := range F
  have hOpen (A : S) : IsOpen A.val := by
    obtain ⟨x, hx⟩ := A.property
    rw [← hx]
    exact hD.connectedComponentIn
  have hSub (A : S) : A.val ⊆ D := by
    obtain ⟨x, hx⟩ := A.property
    rw [← hx]
    exact connectedComponentIn_subset _ _
  have hNon (A : S) : A.val.Nonempty := by
    obtain ⟨x, hx⟩ := A.property
    rw [← hx]
    exact ⟨x.val, mem_connectedComponentIn x.property⟩
  have hComponent (A : S) (x : Q) (hx : x ∈ A.val) : connectedComponentIn D x = A.val := by
    obtain ⟨y, hy⟩ := A.property
    have hxy : x ∈ F y := hy.symm ▸ hx
    exact (connectedComponentIn_eq hxy).symm.trans hy
  have hDis : Pairwise (fun A B : S => Disjoint A.val B.val) := by
    intro A B hAB
    exact Set.disjoint_left.mpr (fun x hxA hxB => hAB (Subtype.ext
      ((hComponent A x hxA).symm.trans (hComponent B x hxB))))
  let : Countable S := hDis.countable_of_isOpen_disjoint hOpen hNon
  have hFront (A : S) : frontier A.val ⊆ frontier D := by
    intro p hp
    rw [(hOpen A).frontier_eq] at hp
    rw [hD.frontier_eq]
    refine ⟨closure_mono (hSub A) hp.1, ?_⟩
    intro hpD
    have hN := hD.connectedComponentIn (x := p) |>.mem_nhds (mem_connectedComponentIn hpD)
    obtain ⟨w, hw, hA⟩ := mem_closure_iff_nhds.mp hp.1 _ hN
    have h := (connectedComponentIn_eq hw).trans (hComponent A w hA)
    exact hp.2 (h ▸ mem_connectedComponentIn hpD)
  have hLocal (A : S) {q : Q} (hq : q ∈ frontier A.val) :
      ∃ V ∈ 𝓝 q, D ∩ V ⊆ A.val := by
    obtain ⟨V, hV, _, hConn⟩ := actual_smooth_domain_preconnected_boundary_slices Γ D hSmooth
      q (hFront A hq) univ univ_mem
    obtain ⟨w, hw, hwA⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hq) V hV
    refine ⟨V, hV, ?_⟩
    rw [← hComponent A w hwA]
    exact hConn.subset_connectedComponentIn ⟨hSub A hwA, hw⟩ inter_subset_left
  have hSmoothA (A : S) : HasNativeSmoothBoundary Γ A.val := by
    intro z hz
    obtain ⟨W, g, hW, hzW, hg, hzero, hregular, hSign⟩ := hSmooth z (hFront A hz)
    obtain ⟨V, hV, hContained⟩ := hLocal A hz
    let proj : ℂ → Q := π ∘ UpperHalfPlane.ofComplex
    have hCont : ContinuousAt proj (z : ℂ) := (OrbitSurface.continuous_projection Γ).continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) z.im_pos).continuousAt
    have hN : proj ⁻¹' V ∈ 𝓝 (z : ℂ) := by
      apply hCont.preimage_mem_nhds
      simpa only [proj, Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hV
    obtain ⟨W', hW'V, hW', hzW'⟩ := mem_nhds_iff.mp hN
    refine ⟨W ∩ W', g, hW.inter hW', ⟨hzW, hzW'⟩, hg.mono inter_subset_left,
      hzero, hregular, fun w hw => ?_⟩
    have hWV : π w ∈ V := by
      have h := hW'V hw.2
      change π (UpperHalfPlane.ofComplex (w : ℂ)) ∈ V at h
      simpa only [UpperHalfPlane.ofComplex_apply] using h
    exact ⟨fun h => (hSign w hw.1).mp (hSub A h), fun h =>
      hContained ⟨(hSign w hw.1).mpr h, hWV⟩⟩
  have hFrontDis : Pairwise (fun A B : S => Disjoint (frontier A.val) (frontier B.val)) := by
    intro A B hAB
    refine Set.disjoint_left.mpr (fun q hqA hqB => ?_)
    obtain ⟨V, hV, hSubV⟩ := hLocal A hqA
    obtain ⟨z, hzV, hzB⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hqB) V hV
    exact (Set.disjoint_left.mp (hDis hAB)) (hSubV ⟨hSub B hzB, hzV⟩) hzB
  have hCover : (⋃ A : S, A.val) = D := by
    apply Subset.antisymm (iUnion_subset hSub)
    intro x hx
    let y : D := ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨⟨F y, mem_range_self y⟩, mem_connectedComponentIn hx⟩
  have hArea : (∑' A : S, μ A.val) = μ D := by
    rw [← measure_iUnion hDis (fun A => (hOpen A).measurableSet), hCover]
  have hFrontBound : (∑' A : S, ν (frontier A.val)) ≤ ν (frontier D) := by
    rw [← measure_iUnion hFrontDis (fun _ => isClosed_frontier.measurableSet)]
    exact measure_mono (iUnion_subset hFront)
  have hA (A : S) : μ A.val ≠ 0 := ((hOpen A).measure_pos μ (hNon A)).ne'
  have hKF : μ (closure D) ≠ ⊤ := hK.measure_lt_top.ne
  have hAD : μ D ≠ ⊤ := ne_top_of_le_ne_top hKF (measure_mono subset_closure)
  have hAF (A : S) : μ A.val ≠ ⊤ := ne_top_of_le_ne_top hAD (measure_mono (hSub A))
  let u := ν (frontier D) / μ D
  have hAreaP : μ D ≠ 0 := (hD.measure_pos μ hne).ne'
  have hu : u * μ D = ν (frontier D) := by
    change (ν (frontier D) / μ D) * μ D = _
    rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hAreaP hAD, mul_one]
  have hPick : ∃ A : S, ν (frontier A.val) / μ A.val ≤ u := by
    by_contra! h
    obtain ⟨x, hx⟩ := hne
    let y : D := ⟨x, hx⟩
    let A₀ : S := ⟨F y, mem_range_self y⟩
    have hLt (A : S) : u * μ A.val < ν (frontier A.val) := by
      apply lt_of_not_ge
      intro hh
      exact (not_le_of_gt (h A)) ((ENNReal.div_le_iff_le_mul (Or.inl (hA A)) (Or.inl (hAF A))).mpr
        (by simpa only [mul_comm] using hh))
    have hFinite : (∑' A : S, u * μ A.val) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left, hArea]
      exact ENNReal.mul_ne_top ((h A₀).trans_le le_top).ne hAD
    have hStrict := ENNReal.tsum_lt_tsum hFinite (fun A => (hLt A).le) (hLt A₀)
    rw [ENNReal.tsum_mul_left, hArea, hu] at hStrict
    exact (not_le_of_gt hStrict) hFrontBound
  obtain ⟨A, hChosen⟩ := hPick
  obtain ⟨x, hx⟩ := A.property
  refine ⟨x.val, x.property, ?_⟩
  change IsOpen (F x) ∧ IsConnected (F x) ∧ closure (F x) ⊆ closure D ∧
    HasNativeSmoothBoundary Γ (F x) ∧ ν (frontier (F x)) / μ (F x) ≤ u
  rw [hx]
  exact ⟨hOpen A, ⟨hNon A, hx ▸ isPreconnected_connectedComponentIn⟩,
    closure_mono (hSub A), hSmoothA A, hChosen⟩

/-- The original Dirichlet perimeter infimum is taken inside the original
core and uses the full physical frontier rather than a relative one. -/
def originalCoreDirichletCheeger (M : Set Q) : ℝ≥0∞ :=
  ⨅ (D : Set Q) (_ : IsOpen D ∧ D.Nonempty ∧ closure D ⊆ interior M ∧ HasNativeSmoothBoundary Γ D),
    ν (frontier D) / μ D

/-- Connected domains suffice in the original Dirichlet comparison. -/
theorem original_core_dirichlet_cheeger_connected (M : Set Q) (hM : IsCompact M) :
    originalCoreDirichletCheeger Γ M =
      ⨅ (D : Set Q) (_ : (IsOpen D ∧ D.Nonempty ∧ closure D ⊆ interior M ∧
        HasNativeSmoothBoundary Γ D) ∧ IsConnected D), ν (frontier D) / μ D := by
  unfold originalCoreDirichletCheeger
  apply le_antisymm
  · refine le_iInf fun D => le_iInf fun h => iInf_le_of_le D (iInf_le _ h.1)
  · refine le_iInf fun D => le_iInf fun h => ?_
    have hK : IsCompact (closure D) := hM.of_isClosed_subset isClosed_closure
      (h.2.2.1.trans interior_subset)
    obtain ⟨x, _, hOpen, hConn, hSub, hSmooth, hRatio⟩ :=
      original_smooth_domain_connected_perimeter_ratio Γ D h.1 h.2.1 hK h.2.2.2
    let C := connectedComponentIn D x
    have hC : (IsOpen C ∧ C.Nonempty ∧ closure C ⊆ interior M ∧ HasNativeSmoothBoundary Γ C) ∧
        IsConnected C := ⟨⟨hOpen, hConn.nonempty, hSub.trans h.2.2.1, hSmooth⟩, hConn⟩
    exact iInf_le_of_le C (iInf_le_of_le hC hRatio)

end WP.V5.Stage1.DenseCuspZero
