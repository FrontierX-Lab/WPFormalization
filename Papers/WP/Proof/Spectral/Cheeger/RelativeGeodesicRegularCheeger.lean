import Papers.WP.Proof.External.Classical.CompactRelativeLevelComponents
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAnalyticGap

/-! The analytic part of M.1 needs a length bound only for finite smooth
relative cuts. Actual smooth tests on the canonical double give precisely
those cuts almost everywhere in the coarea argument. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set MeasureTheory
open scoped _root_.Topology ENNReal NNReal UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel Axial PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.Analysis.RelaxedCheeger WP.V5.EndpointCuts
open WP.External.Classical

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "Y" => pieceDomain Δ F z
local notation "X" => Space Γ Y
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "ι" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "μ" => canonicalArea Γ Y
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz

/-- No point of a regular relative level is a local extremum on the
actual closed piece, including the geodesic boundary. -/
private theorem not_isLocalExtr_of_regularRelativeLevel
    (u : X → ℝ) (φ : ℂ → ℝ) (r : ℝ)
    (hval : ∀ w : ℍ, w ∈ Y → φ (w : ℂ) = u ((Q).project w))
    (hreg : RegularRelativeLevel Y φ r)
    {x : X} (hx : u x = r) : ¬ IsLocalExtr u x := by
  obtain ⟨w, hw, hwProj⟩ := (Q).surjective_on_domain x
  have hproj : ContinuousOn (Q).project Y := continuousOn_projection Γ Y (basePoint Y hI)
  have hwlevel : φ (w : ℂ) = r := (hval w hw).trans (hwProj ▸ hx)
  intro he
  have he' : IsLocalExtr u ((Q).project w) := hwProj ▸ he
  have hcomp := he'.comp_continuousOn (Q).project hproj hw
  have heq : u ∘ (Q).project =ᶠ[𝓝[Y] w] φ ∘ ((↑) : ℍ → ℂ) :=
    mem_of_superset self_mem_nhdsWithin (fun a ha => (hval a ha).symm)
  have hlocal := hcomp.congr heq hw
  by_cases hwI : w ∈ interior Y
  · have hwY : Y ∈ 𝓝 w := mem_of_superset (isOpen_interior.mem_nhds hwI) interior_subset
    have huLocal := hlocal.isLocalExtr hwY
    have huφ : IsLocalExtr φ (w : ℂ) := by
      rw [IsLocalExtr, ← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq w]
      exact huLocal
    exact hreg.1 w hw hwlevel huφ.fderiv_eq_zero
  · have hwB : w ∈ frontier Y := ⟨subset_closure hw, hwI⟩
    obtain ⟨A, U, hU, hwU, hboundary, hder⟩ := hreg.2 w hwB hwlevel
    obtain ⟨t, ht⟩ := ((Set.ext_iff.mp hboundary w).mp ⟨hwU, hwB⟩).2
    let a := conjugateAxis A
    have ha : Continuous a := (isometry_conjugateAxis A).continuous
    have htU : t ∈ a ⁻¹' U := by change a t ∈ U; simpa only [a, ht] using hwU
    have hsub : a ⁻¹' U ⊆ a ⁻¹' Y := by
      intro s hsU
      have hsB : a s ∈ frontier Y :=
        (Set.ext_iff.mp hboundary (a s)).mpr ⟨hsU, mem_range_self s⟩ |>.2
      exact (pieceDomain_closed Δ F z).frontier_subset hsB
    have hlocal' : IsLocalExtrOn (φ ∘ ((↑) : ℍ → ℂ)) Y (a t) := by
      change IsLocalExtrOn (φ ∘ ((↑) : ℍ → ℂ)) Y (conjugateAxis A t)
      rwa [ht]
    have hloc := hlocal'.comp_continuousOn a hsub ha.continuousOn htU
    exact hder t ht (hloc.isLocalExtr ((hU.preimage ha).mem_nhds htU)).deriv_eq_zero

/-- A regular compact level gives the finite smooth relative cut needed
by the geometric comparison, on the same carrier used by coarea. -/
theorem finiteCut_smoothRelativeCut_superlevel
    (hlevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (u : X → ℝ) (hu : Continuous u) (hcompact : HasCompactSupport u)
    (φ : ℂ → ℝ) (r : ℝ) (hr : r ≠ 0)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ ActualPDE.upperHalfPlaneSet)
    (hval : ∀ w : ℍ, w ∈ Y → φ (w : ℂ) = u ((Q).project w))
    (hreg : RegularRelativeLevel Y φ r) :
    SmoothRelativeCut Γ Y {x : X | r < u x} := by
  let D : Set X := {x : X | r < u x}
  have hD : IsOpen D := isOpen_lt continuous_const hu
  have hcl : closure D ⊆ {x : X | r ≤ u x} :=
    closure_minimal (fun x hx => (show r < u x from hx).le)
      (isClosed_le continuous_const hu)
  have hfrontier : frontier D = {x : X | u x = r} := by
    rw [hD.frontier_eq]
    ext x
    constructor
    · intro hx
      exact le_antisymm (not_lt.mp hx.2) (hcl hx.1)
    · intro hx
      refine ⟨?_, fun h => (show u x = r from hx).not_gt h⟩
      by_contra hnc
      rw [closure_eq_compl_interior_compl, mem_compl_iff, not_not] at hnc
      have hlocal : IsLocalMax u x := by
        filter_upwards [mem_interior_iff_mem_nhds.mp hnc] with y hy
        exact (not_lt.mp (show ¬ r < u y from hy)).trans_eq hx.symm
      exact not_isLocalExtr_of_regularRelativeLevel Δ hf F hs hd z hz
        u φ r hval hreg hx hlocal.isExtr
  have hregularOpen : interior (closure D) = D := by
    apply le_antisymm ?_ hD.subset_interior_closure
    intro x hx
    by_contra hxD
    have hxlevel : u x = r := le_antisymm (not_lt.mp hxD) (hcl (interior_subset hx))
    have hlocal : IsLocalMin u x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
      exact hxlevel.le.trans (hcl hy)
    exact not_isLocalExtr_of_regularRelativeLevel Δ hf F hs hd z hz
      u φ r hval hreg hxlevel hlocal.isExtr
  have hcompactLevel : IsCompact {x : X | u x = r} := by
    refine hcompact.of_isClosed_subset (isClosed_eq hu continuous_const) ?_
    intro x hx
    apply subset_tsupport
    exact fun h => hr (hx.symm.trans h)
  refine ⟨hD, hregularOpen, ?_⟩
  change ∃ _, _
  rw [hfrontier]
  exact hlevels u φ r hφ hval hreg hcompactLevel


private theorem ae_shift_sqrt_of_ae {P : ℝ → Prop} (hP : ∀ᵐ r : ℝ ∂volume, P r)
    (c : ℝ) : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), P (c + Real.sqrt t) := by
  classical
  let b : ℝ → ℝ := fun r => (r - c) ^ 2
  have hnull : volume (b '' {r | ¬ P r}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (by unfold b; fun_prop) (ae_iff.mp hP)
  have he : ∀ᵐ t : ℝ ∂volume, t ∉ b '' {r | ¬ P r} := by
    rw [ae_iff]
    have heq : {t : ℝ | ¬ ¬ t ∈ b '' {r | ¬ P r}} = b '' {r | ¬ P r} := by
      ext t
      exact not_not
    rwa [heq]
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae he] with t ht hn
  by_contra hnot
  apply hn
  refine ⟨c + Real.sqrt t, hnot, ?_⟩
  dsimp only [b]
  rw [add_sub_cancel_left, Real.sq_sqrt ht.le]

private theorem shift_sqrt_superlevel_eq (u : X → ℝ) (c : ℝ) {t : ℝ} (ht : 0 < t) :
    {x : X | c + Real.sqrt t < u x} = {x : X | t < max (u x - c) 0 ^ 2} := by
  ext x
  change c + Real.sqrt t < u x ↔ t < max (u x - c) 0 ^ 2
  rw [← Real.sqrt_lt ht.le (le_max_right (u x - c) 0), lt_max_iff]
  have hs := Real.sqrt_nonneg t
  have hnot : ¬ Real.sqrt t < 0 := not_lt.mpr hs
  simpa only [hnot, or_false, lt_sub_iff_add_lt, add_comm (Real.sqrt t) c]

private theorem area_smallerSideArea_eq [IsFiniteMeasure μ]
    (D : Set X) (h : μ D ≤ μ univ / 2) :
    ENNReal.ofReal (smallerSideArea Γ Y D) = μ D := by
  have hreal := ENNReal.toReal_mono
    (ENNReal.div_ne_top (measure_ne_top μ univ) (by norm_num)) h
  have hdivide : (μ univ / 2).toReal = (μ univ).toReal / 2 := by
    simp [ENNReal.toReal_div]
  rw [hdivide] at hreal
  unfold smallerSideArea Measure.real
  rw [min_eq_left (by linarith : (μ D).toReal ≤ (μ univ).toReal - (μ D).toReal),
    ENNReal.ofReal_toReal (measure_ne_top μ D)]

include hf hs hd in
private theorem ae_positive_level_bound_of_smooth_cuts [IsFiniteMeasure μ] {h : ℝ≥0∞}
    (hsard : ScalarPlanarSard) (hlevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (hcut : ∀ D : Set X, SmoothRelativeCut Γ Y D →
      h * ENNReal.ofReal (smallerSideArea Γ Y D) ≤ relativeCutLength Γ Y D)
    (u : X → ℝ) (hu : Continuous u) (hcomp : HasCompactSupport u)
    (hsmooth : ContDiffOn ℝ 1 (domainPlaneLift Γ Y hI (fun x => (u x : ℂ))) (planeInterior Y))
    (φ : ℂ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ ActualPDE.upperHalfPlaneSet)
    (hval : ∀ w : ℍ, w ∈ Y → φ (w : ℂ) = u ((Q).project w))
    (c : ℝ) (hc : μ {x | c < u x} ≤ μ univ / 2) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      let D := {x : X | t < max (u x - c) 0 ^ 2}
      ∀ hD : MeasurableSet D, ∀ hfin : μ D ≠ ⊤, h * μ D ≤ perimeter μ D hD hfin := by
  have hr : ∀ᵐ r : ℝ ∂volume, r ≠ 0 ∧ RegularRelativeLevel Y φ r := by
    have hn : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by
      rw [ae_iff]
      simpa using (Real.volume_singleton (a := 0))
    exact hn.and (ae_regularRelativeLevel Y (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
      hsard φ hφ)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_shift_sqrt_of_ae hr c] with t ht hreg
  dsimp
  rw [← shift_sqrt_superlevel_eq Δ F z u c ht]
  let r := c + Real.sqrt t
  let D : Set X := {x | r < u x}
  have hDcut : SmoothRelativeCut Γ Y D :=
    finiteCut_smoothRelativeCut_superlevel Δ hf F hs hd z hz hlevels
      u hu hcomp φ r hreg.1 hφ hval hreg.2
  have hhalf : μ D ≤ μ univ / 2 :=
    (measure_mono (show D ⊆ {x | c < u x} from fun x hx =>
      (le_add_of_nonneg_right (Real.sqrt_nonneg t)).trans_lt hx)).trans hc
  let f := finiteCutComplexRealLevelLift Δ F z hz u
  have he (w : ℍ) (hw : w ∈ Y) : φ (w : ℂ) = f (w : ℂ) := by
    rw [hval w hw]
    change u ((Q).project w) =
      (domainPlaneLift Γ Y hI (fun x => (u x : ℂ)) (w.re, w.im)).re
    rw [domainPlaneLift_coords]
    rfl
  have hin : ∀ w : ℍ, w ∈ interior Y → f (w : ℂ) = r → fderiv ℝ f (w : ℂ) ≠ 0 := by
    intro w hw hwlevel
    have hEq : φ =ᶠ[𝓝 (w : ℂ)] f := by
      have ho : IsOpen (((↑) : ℍ → ℂ) '' interior Y) :=
        UpperHalfPlane.isOpenEmbedding_coe.isOpenMap (interior Y) isOpen_interior
      refine mem_of_superset (ho.mem_nhds ⟨w, hw, rfl⟩) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact he p (interior_subset hp)
    rw [← hEq.fderiv_eq]
    apply hreg.2.1 w (interior_subset hw)
    exact (he w (interior_subset hw)).trans hwlevel
  intro hD hfin
  refine (le_of_eq (congrArg (h * ·) (area_smallerSideArea_eq Δ F z D hhalf).symm)).trans
    ((hcut D hDcut).trans ?_)
  unfold relativeCutLength
  rw [finiteCut_relativeInterior_eq Δ F z hz]
  exact finiteCut_regular_level_interior_length_le_relaxed_perimeter Δ F z hz
    u hu r hsmooth hin hD hfin

include hf hs hd

/-- The real weak inequality at (h^2/4) on the original quotient only
uses the geometric length/area comparison for finite smooth cuts. -/
theorem finiteCut_compactRealWeakVariance_of_smooth_relative_cuts {h : ℝ≥0∞}
    (hsard : ScalarPlanarSard) (hlevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (hh : h ≠ ⊤)
    (hcut : ∀ D : Set X, SmoothRelativeCut Γ Y D →
      h * ENNReal.ofReal (smallerSideArea Γ Y D) ≤ relativeCutLength Γ Y D) :
    CompactRealWeakVarianceBound Γ Y hI (h ^ (2 : ℕ) / 4) := by
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (Q).finite_area⟩
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  intro f _ hfL2 gx gy hw hfinite
  have hk : h ^ (2 : ℕ) / 4 ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.pow_ne_top hh) (by norm_num)
  refine finiteCut_real_weak_variance_from_smooth_double_tests Δ hf F hs hd z hz hk
    ?_ f hfL2 (fun p => (gx p : ℂ)) (fun p => (gy p : ℂ)) hw (lt_top_iff_ne_top.mpr hfinite)
  intro u K hComp hLip hSmooth hDouble
  obtain ⟨v, hv, hRest⟩ := hDouble
  let φ : ℂ → ℝ := fun p => (ActualPDE.zeroExtendedLift E v p).re
  have hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ ActualPDE.upperHalfPlaneSet :=
    Complex.reCLM.contDiff.comp_contDiffOn hv
  have hval (w : ℍ) (hw : w ∈ Y) : φ (w : ℂ) = u ((Q).project w) := by
    rw [hRest]
    change (ActualPDE.zeroExtendedLift E v (w : ℂ)).re = (v (ι ((Q).project w))).re
    rw [finiteCutEvenIncludePoint_project Δ hf F hs hd z hz w hw]
    have hpos : 0 < (w : ℂ).im := w.im_pos
    rw [ActualPDE.zeroExtendedLift, dite_eq_left hpos]
    rfl
  have hplus := ae_positive_level_bound_of_smooth_cuts Δ hf F hs hd z hz hsard hlevels hcut
    u hLip.continuous hComp hSmooth φ hφ hval
  have hminus (c : ℝ) (hc : μ {x | u x < c} ≤ μ univ / 2) :
      ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
        let D := {x : X | t < max (c - u x) 0 ^ 2}
        ∀ hD : MeasurableSet D, ∀ hfin : μ D ≠ ⊤, h * μ D ≤ perimeter μ D hD hfin := by
    have hnegLift :
        domainPlaneLift Γ Y hI (fun x => ((-u x : ℝ) : ℂ)) =
          -(domainPlaneLift Γ Y hI (fun x => (u x : ℂ))) := by
      funext p
      by_cases hp : 0 < p.2 <;> simp [domainPlaneLift, hp]
    have hnegSmooth : ContDiffOn ℝ 1
        (domainPlaneLift Γ Y hI (fun x => ((-u x : ℝ) : ℂ))) (planeInterior Y) := by
      rw [hnegLift]
      exact hSmooth.neg
    simpa only [Pi.neg_apply, neg_sub_neg] using
      ae_positive_level_bound_of_smooth_cuts Δ hf F hs hd z hz hsard hlevels hcut
        (-u) hLip.continuous.neg hComp.neg hnegSmooth (-φ) hφ.neg
        (fun w hw => congrArg Neg.neg (hval w hw)) (-c)
        (by simpa only [Pi.neg_apply, neg_lt_neg_iff] using hc)
  obtain ⟨c, _, _, hmedian⟩ := finiteCut_c1_compact_median_weak_energy_bound
    Δ hf F hs hd z hz hLip hComp hSmooth hh hplus hminus
  have hu : MemLp u 2 μ := hLip.continuous.memLp_of_hasCompactSupport hComp
  have huC := Complex.ofRealCLM.comp_memLp' hu
  have hvar := complex_average_minimizes_square_mass μ (fun x => (u x : ℂ)) huC (c : ℂ)
  refine (mul_le_mul_of_nonneg_left hvar bot_le).trans ?_
  have hcenter :
      (∫⁻ x, ENNReal.ofReal (‖(u x : ℂ) - (c : ℂ)‖ ^ 2) ∂μ) =
        ∫⁻ x, ENNReal.ofReal ((u x - c) ^ 2) ∂μ := by
    apply lintegral_congr
    intro x
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hcenter]
  exact hmedian

/-- The actual Neumann variance gap from the length bound for the
original finite smooth cut class in M.1. -/
theorem finiteCut_neumann_cheeger_of_smooth_relative_cuts {h : ℝ≥0∞}
    (hsard : ScalarPlanarSard) (hlevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    (hh : h ≠ ⊤)
    (hcut : ∀ D : Set X, SmoothRelativeCut Γ Y D →
      h * ENNReal.ofReal (smallerSideArea Γ Y D) ≤ relativeCutLength Γ Y D) :
    originalNeumannVarianceGap Γ Y hI (h ^ (2 : ℕ) / 4).toReal := by
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (Q).finite_area⟩
  apply original_finiteCut_neumann_variance_gap_of_compact_weak Δ hf F hs hd z hz
  intro f hsupp hL2 gx gy hw hfin
  rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top (ENNReal.pow_ne_top hh) (by norm_num))]
  exact compact_weak_variance_bound_of_real_parts Γ Y hI
    (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    (h ^ (2 : ℕ) / 4)
    (finiteCut_compactRealWeakVariance_of_smooth_relative_cuts Δ hf F hs hd z hz hsard hlevels hh hcut)
    f hsupp hL2 gx gy hw hfin

/-- A compact regular level contained in the physical interior has only
closed components. This handles the final identification after rounding. -/
theorem smoothInternalCut_of_compact_regular_frontier
    (hLevel : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz)
    {A : Set X} (hE : IsOpen A) (hRegOpen : interior (closure A) = A)
    (hCompact : IsCompact (frontier A)) (hInterior : frontier A ⊆ relativeInterior Γ Y)
    (u : X → ℝ) (φ : ℂ → ℝ)
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) φ ActualPDE.upperHalfPlaneSet)
    (hProjection : ∀ w : ℍ, w ∈ Y →
      φ (w : ℂ) = u ((finiteCutQuotientSurface Δ hf F hs hd z hz).project w))
    (hRegular : RegularRelativeLevel Y φ 0)
    (hZero : {x : X | u x = 0} = frontier A) : SmoothInternalCut Γ Y A := by
  obtain ⟨n, m, f, a, hf', ha, hDisjoint, _, _, hTrace⟩ :=
    hLevel u φ 0 hSmooth hProjection hRegular (hZero.symm ▸ hCompact)
  rw [hZero] at hTrace
  have hm : m = 0 := by
    by_contra h
    let j : Fin m := ⟨0, Nat.pos_of_ne_zero h⟩
    have hAt : a j 0 ∈ frontier A := by
      rw [hTrace]
      exact Or.inr (mem_iUnion.mpr ⟨j, mem_range_self 0⟩)
    exact (ha j).2.1 (hInterior hAt)
  subst m
  exact ⟨hE, hRegOpen, n, f, hf', hDisjoint, by simpa using hTrace⟩

end WP.Spectral.RelativeGeodesic
