import Papers.WP.Proof.Geometry.CuspOpeningAxisTransport
import Papers.WP.Proof.Geometry.CuspOpeningWedgeWeak

/-! The actual retained piece of the opening wedge below the physical
axis. The cutoff is already constant above its old seam height. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory Filter
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel

private theorem width_monotone_nonneg {d : ℝ} (hd : 0 < d) :
    MonotoneOn (wedgeWidth d) (Ici 0) := by
  intro x hx y hy hxy
  have hsq : x^2 ≤ y^2 := (sq_le_sq₀ hx hy).mpr hxy
  have hr : 1-4*d^2*y^2 ≤ 1-4*d^2*x^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4*d^2)]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (Real.sqrt_le_sqrt hr) 1) (by positivity)

theorem opening_wedge_width_at_curved_rib {d : ℝ} (hd : 0 < d) (h1 : d ≤ 1) :
    wedgeWidth d (openingRibHeight d) = 1/(1+d) := by
  have hn : 1+d ≠ 0 := by positivity
  have hr : 1-4*d^2*openingRibHeight d^2 = ((1-d)/(1+d))^2 := by
    rw [openingRibHeight_sq hd,div_pow]
    field_simp [hd.ne', hn]
    ring
  rw [wedgeWidth,hr,Real.sqrt_sq (div_nonneg (sub_nonneg.mpr h1) (by positivity))]
  field_simp [hd.ne',hn]
  ring

/-- The open warped region inside the original physical geodesic axis. -/
def openingRetainedWedge (d : ℝ) : Set Plane :=
  openingWedgeInterior d (openingAxisRadius d) ∩
    {p | (p.2-1/2)^2+p.1^2 < openingAxisRadius d^2}

theorem isOpen_openingRetainedWedge (d : ℝ) : IsOpen (openingRetainedWedge d) :=
  (isOpen_openingWedgeInterior _ _).inter
    (isOpen_lt (by fun_prop) continuous_const)

/-- The whole below-cutoff interpolation is contained in the retained
piece. This uses the literal curved-rib intersection and its radius, not
a maximal-height assumption for a separate comparison wedge. -/
theorem opening_below_cutoff_inside_retained {d Y : ℝ} (hd : 0 < d) (h1 : d ≤ 1)
    (hYr : Y < openingRibHeight d) :
    openingWedgeInterior d Y ⊆ openingRetainedWedge d := by
  intro p hp
  have hy := hp.1.1
  have hyr : p.1 < openingRibHeight d := hp.1.2.trans hYr
  have hWidth := (width_monotone_nonneg hd hy.le (openingRibHeight_pos hd).le hyr.le).trans_eq
    (opening_wedge_width_at_curved_rib hd h1)
  have hx : |p.2-1/2| ≤ 1/2+1/(1+d) := by
    have hx₁ : -wedgeWidth d p.1 < p.2 := hp.2.1
    have hx₂ : p.2 < 0 := hp.2.2
    have hLower : -(1/(1+d)) ≤ p.2 := (neg_le_neg hWidth).trans hx₁.le
    apply abs_le.mpr
    have hpos : 0 < 1/(1+d) := by positivity
    constructor <;> linarith only [hLower,hx₂,hpos]
  have hx2 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 1/2+1/(1+d))).mpr hx
  rw [sq_abs] at hx2
  have hyr2 := (sq_lt_sq₀ hy.le (openingRibHeight_pos hd).le).mpr hyr
  have hn : 1+d ≠ 0 := by positivity
  have hR : (1/2+1/(1+d))^2+openingRibHeight d^2=openingAxisRadius d^2 := by
    rw [openingRibHeight_sq hd,openingAxisRadius_sq hd]
    field_simp [hd.ne',hn]
    ring
  have ha : (p.2-1/2)^2+p.1^2 < openingAxisRadius d^2 := by linarith only [hR,hx2,hyr2]
  have hyR : p.1 < openingAxisRadius d :=
    (sq_lt_sq₀ hy.le (openingAxisRadius_pos hd).le).mp
      ((le_add_of_nonneg_left (sq_nonneg (p.2-1/2))).trans_lt ha)
  exact ⟨⟨⟨hy,hyR⟩,hp.2⟩,ha⟩

/-- The full interpolation is already constant once both seam heights
are in the old plateau. This also includes its exact cutoff seam. -/
theorem opening_interpolation_one_above {d Y y x : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hdy : d*y ≤ 1/4) (hyY : Y ≤ y) {f : ℝ → ℝ}
    (hplateau : ∀ s ≥ Y, logOpeningTrace f s = 1) :
    wedgeInterpolation d (logOpeningTrace f) x y = 1 := by
  have hs := hyY.trans (seamHeight_bounds hd hy hdy).1
  simp [wedgeInterpolation,hplateau y hyY,hplateau _ hs]

/-- No weak energy is lost by trimming away the upper constant region. -/
theorem opening_gradient_zero_above {d Y y x : ℝ} (hd : 0 < d) (hy : 0 < y)
    (hdy : d*y < 1/4) (hyY : Y < y) {f : ℝ → ℝ}
    (hplateau : ∀ s ≥ Y, logOpeningTrace f s = 1) :
    wedgeGradientSquared d (logOpeningTrace f) x y = 0 := by
  have hX : (fun u => wedgeInterpolation d (logOpeningTrace f) u y) = fun _ : ℝ => 1 := by
    funext u
    exact opening_interpolation_one_above hd hy.le hdy.le hyY.le hplateau
  have hset : IsOpen {z : ℝ | Y < z ∧ 0 < z ∧ d*z < 1/4} :=
    (isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt (continuous_const.mul continuous_id) continuous_const))
  have hEv : (fun v => wedgeInterpolation d (logOpeningTrace f) x v) =ᶠ[𝓝 y] (fun _ : ℝ => 1) := by
    filter_upwards [hset.mem_nhds (show y ∈ {z : ℝ | Y < z ∧ 0 < z ∧ d*z < 1/4} from ⟨hyY,hy,hdy⟩)]
    with z hz
    exact opening_interpolation_one_above hd hz.2.1.le hz.2.2.le hz.1.le hplateau
  rw [wedgeGradientSquared,hX,hEv.deriv_eq]
  simp

/-- Actual area and energy of the retained piece. Both bounds are
independent of the ideal corner and the height of the unused portion. -/
theorem opening_retained_wedge_costs {d Y : ℝ} (hd : 0 < d)
    (hDY : d*Y ≤ 1/4) (hDR : d*openingAxisRadius d ≤ 1/4)
    {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f)
    (hplateau : ∀ s ≥ Y, logOpeningTrace f s = 1) :
    (∫⁻ p in openingRetainedWedge d, ENNReal.ofReal (1/p.1^2)) ≤
      ENNReal.ofReal (2*d*openingAxisRadius d) ∧
    (∫⁻ p in openingRetainedWedge d, ENNReal.ofReal
      (wedgeGradientSquared d (logOpeningTrace f) p.2 p.1)) ≤ ENNReal.ofReal (147*(M:ℝ)^2*d*Y) := by
  have hS : openingRetainedWedge d ⊆ openingWedgeRegion d (openingAxisRadius d) :=
    fun _ hp => ⟨Ioo_subset_Ioc_self hp.1.1,Ioo_subset_Icc_self hp.1.2⟩
  constructor
  · exact (lintegral_mono' (Measure.restrict_mono hS le_rfl) le_rfl).trans
      (openingWedge_hyperbolic_area_le hd hDR)
  · apply le_trans _ (openingWedge_actual_energy_le hd hDY hM)
    rw [←lintegral_indicator (isOpen_openingRetainedWedge d).measurableSet,
      ←lintegral_indicator (measurableSet_openingWedgeRegion d Y)]
    apply lintegral_mono
    intro p
    by_cases hp : p ∈ openingRetainedWedge d
    · rw [indicator_of_mem hp]
      by_cases hyY : p.1 ≤ Y
      · have hTarget : p ∈ openingWedgeRegion d Y := ⟨⟨hp.1.1.1,hyY⟩,Ioo_subset_Icc_self hp.1.2⟩
        rw [indicator_of_mem hTarget]
      · have hyD : d*p.1 < 1/4 :=
          (mul_lt_mul_of_pos_left hp.1.1.2 hd).trans_le hDR
        rw [opening_gradient_zero_above hd hp.1.1.1 hyD (lt_of_not_ge hyY) hplateau,ENNReal.ofReal_zero]
        exact bot_le
    · rw [indicator_of_notMem hp]
      exact bot_le

/-- Weak regularity on the interior of the actual retained piece. No
transmission on a new quotient seam is assumed or concluded here. -/
theorem opening_retained_wedge_weak_gradient {d : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4)
    {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f) :
    let F (p : Plane) := wedgeInterpolation d (logOpeningTrace f) p.2 p.1
    WeakGradientOn (openingRetainedWedge d) (fun p => (F p : ℂ))
      (fun p => ((lineDeriv ℝ F p (1,0) : ℝ) : ℂ))
      (fun p => ((lineDeriv ℝ F p (0,1) : ℝ) : ℂ)) :=
  weakGradientOn_mono inter_subset_left (openingWedge_weak_gradient hd hDR hM)

/-- The actual point of a vertical rail at positive physical height. -/
def openingRailPoint (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x,y⟩,hy⟩

/-- The actual old cutoff restricted to the normalized rail, in its
physical hyperbolic arclength coordinate. -/
def oldQuotientRailTrace (Γ : Subgroup SL(2,ℝ)) (φ : OrbitSurface Γ → ℝ) (s : ℝ) : ℝ :=
  φ (OrbitSurface.projection Γ (openingRailPoint 0 (Real.exp s) (Real.exp_pos _)))

theorem oldQuotientRailTrace_lipschitz (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    {φ : OrbitSurface Γ → ℝ} {M : NNReal} (hφ : LipschitzWith M φ) :
    LipschitzWith M (oldQuotientRailTrace Γ φ) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  let l (s : ℝ) := openingRailPoint 0 (Real.exp s) (Real.exp_pos _)
  have hi : Isometry l := UpperHalfPlane.isometry_vertical_line 0
  exact (hφ.dist_le_mul (OrbitSurface.projection Γ (l a)) (OrbitSurface.projection Γ (l b))).trans
    (mul_le_mul_of_nonneg_left ((OrbitSurface.dist_projection_le Γ _ _).trans_eq (hi.dist_eq a b)) M.2)

theorem oldQuotientRailTrace_left (Γ : Subgroup SL(2,ℝ)) (φ : OrbitSurface Γ → ℝ)
    {y : ℝ} (hy : 0 < y) :
    logOpeningTrace (oldQuotientRailTrace Γ φ) y =
      φ (OrbitSurface.projection Γ (openingRailPoint 0 y hy)) := by
  unfold logOpeningTrace oldQuotientRailTrace
  congr 2
  apply UpperHalfPlane.ext
  change (⟨0,Real.exp (Real.log y)⟩ : ℂ) = ⟨0,y⟩
  rw [Real.exp_log hy]

/-- Exact matching of the old two traces, using the actual parabolic
period one rather than an imposed equality of two unrelated functions. -/
theorem oldQuotientRailTrace_right_of_period (Γ : Subgroup SL(2,ℝ))
    (hPeriod : ∀ z : ℍ,
      OrbitSurface.projection Γ (openingMatrix 0 • z) = OrbitSurface.projection Γ z)
    (φ : OrbitSurface Γ → ℝ) {y : ℝ} (hy : 0 < y) :
    logOpeningTrace (oldQuotientRailTrace Γ φ) y =
      φ (OrbitSurface.projection Γ (openingRailPoint 1 y hy)) := by
  rw [oldQuotientRailTrace_left Γ φ hy]
  have hmap : openingMatrix 0 • openingRailPoint 0 y hy = openingRailPoint 1 y hy := by
    apply UpperHalfPlane.ext
    rw [openingMatrix_smul_coe]
    unfold openingMobius
    simp only [Complex.ofReal_zero,zero_add,zero_mul,div_one]
    apply Complex.ext <;> simp [openingRailPoint,add_comm]
  rw [←hmap,hPeriod]

theorem oldQuotientRailTrace_right (Γ : Subgroup SL(2,ℝ)) (hΓ : openingMatrix 0 ∈ Γ)
    (φ : OrbitSurface Γ → ℝ) {y : ℝ} (hy : 0 < y) :
    logOpeningTrace (oldQuotientRailTrace Γ φ) y =
      φ (OrbitSurface.projection Γ (openingRailPoint 1 y hy)) :=
  oldQuotientRailTrace_right_of_period Γ
    (fun z => OrbitSurface.projection_smul Γ ⟨openingMatrix 0,hΓ⟩ z) φ hy

/-- Both seams use the SAME old cutoff on its original surviving
quotient tiles. The curved point is sent by the actual opening generator
to the matching old vertical point. -/
theorem original_cutoff_matches_opening_seams_of_period (Γ : Subgroup SL(2,ℝ))
    (hPeriod : ∀ z : ℍ,
      OrbitSurface.projection Γ (openingMatrix 0 • z) = OrbitSurface.projection Γ z)
    (φ : OrbitSurface Γ → ℝ)
    {d y : ℝ} (hd : 0 < d) (hy : 0 < y) (hdy : d*y ≤ 1/4) :
    let trace := logOpeningTrace (oldQuotientRailTrace Γ φ)
    let hy' := hy.trans_le (seamHeight_bounds hd hy.le hdy).1
    wedgeInterpolation d trace 0 y = φ (OrbitSurface.projection Γ (openingRailPoint 0 y hy)) ∧
    wedgeInterpolation d trace (-wedgeWidth d y) y =
      φ (OrbitSurface.projection Γ (openingRailPoint 1 (seamHeight d y) hy')) ∧
    openingMatrix d • openingRailPoint (-wedgeWidth d y) y hy =
      openingRailPoint 1 (seamHeight d y) hy' := by
  let trace := logOpeningTrace (oldQuotientRailTrace Γ φ)
  let hy' := hy.trans_le (seamHeight_bounds hd hy.le hdy).1
  obtain ⟨hl,hr⟩ := wedgeInterpolation_seams hd hy hdy trace
  refine ⟨hl.trans (oldQuotientRailTrace_left Γ φ hy),
    hr.trans (oldQuotientRailTrace_right_of_period Γ hPeriod φ hy'),?_⟩
  apply UpperHalfPlane.ext
  rw [openingMatrix_smul_coe]
  have hp : ((openingRailPoint (-wedgeWidth d y) y hy : ℍ):ℂ) =
      -((wedgeWidth d y:ℝ):ℂ)+(y:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [openingRailPoint]
  have hq : ((openingRailPoint 1 (seamHeight d y) hy' : ℍ):ℂ) =
      1+(seamHeight d y:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [openingRailPoint]
  rw [hp,hq]
  exact openingMobius_seam hd hy.le hdy

theorem original_cutoff_matches_opening_seams (Γ : Subgroup SL(2,ℝ))
    (hΓ : openingMatrix 0 ∈ Γ) (φ : OrbitSurface Γ → ℝ)
    {d y : ℝ} (hd : 0 < d) (hy : 0 < y) (hdy : d*y ≤ 1/4) :
    let trace := logOpeningTrace (oldQuotientRailTrace Γ φ)
    let hy' := hy.trans_le (seamHeight_bounds hd hy.le hdy).1
    wedgeInterpolation d trace 0 y = φ (OrbitSurface.projection Γ (openingRailPoint 0 y hy)) ∧
    wedgeInterpolation d trace (-wedgeWidth d y) y =
      φ (OrbitSurface.projection Γ (openingRailPoint 1 (seamHeight d y) hy')) ∧
    openingMatrix d • openingRailPoint (-wedgeWidth d y) y hy =
      openingRailPoint 1 (seamHeight d y) hy' :=
  original_cutoff_matches_opening_seams_of_period Γ
    (fun z => OrbitSurface.projection_smul Γ ⟨openingMatrix 0,hΓ⟩ z) φ hd hy hdy

/-- The retained region has the (O.2) area and Dirichlet costs at the
literal physical waist length, for actual globally Lipschitz old
cutoffs with the original high-cusp plateau. -/
theorem opening_retained_wedge_physical_costs :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (L : ℝ) (_hL : 0 < L) (Y : ℝ) (_hY : 1 < Y), L*Y ≤ ε →
    ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
      (φ : OrbitSurface Γ → ℝ) (M : NNReal), LipschitzWith M φ →
      (∀ y ≥ Y, ∀ hy : 0 < y, φ (OrbitSurface.projection Γ (openingRailPoint 0 y hy)) = 1) →
      let d := openingStrength L
      let trace := logOpeningTrace (oldQuotientRailTrace Γ φ)
      openingWedgeInterior d Y ⊆ openingRetainedWedge d ∧
      (∫⁻ p in openingRetainedWedge d, ENNReal.ofReal (1/p.1^2)) ≤ ENNReal.ofReal (C*L) ∧
      (∫⁻ p in openingRetainedWedge d, ENNReal.ofReal (wedgeGradientSquared d trace p.2 p.1)) ≤
        ENNReal.ofReal (C*(M:ℝ)^2*L^2*Y) := by
  obtain ⟨ε,A,hε,hA,hgeom⟩ := opening_local_smallness_at_physical_length
  let C := max (2*A) (147*A^2/4)
  refine ⟨ε,C,hε,(mul_pos (by norm_num) hA).trans_le (le_max_left _ _),?_⟩
  intro L hL Y hY hSmall Γ hdis φ M hφ hplt
  let d := openingStrength L
  have hd : 0 < d := openingStrength_pos hL
  have hY₀ : 0 < Y := zero_lt_one.trans hY
  obtain ⟨h1,hD,hDY,hDR,hR,hArea⟩ := hgeom L hL Y hY hSmall
  have htrace : ∀ y ≥ Y, logOpeningTrace (oldQuotientRailTrace Γ φ) y = 1 := by
    intro y hy
    rw [oldQuotientRailTrace_left Γ φ (hY₀.trans_le hy)]
    exact hplt y hy _
  obtain ⟨hA',hE'⟩ := opening_retained_wedge_costs hd hDY hDR
    (oldQuotientRailTrace_lipschitz Γ hφ) htrace
  refine ⟨opening_below_cutoff_inside_retained hd h1 hR,hA'.trans ?_,hE'.trans ?_⟩
  · apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 2*(A*L) := by linarith
      _ = (2*A)*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hL.le
  · apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 147*(M:ℝ)^2*((A*L)^2/4)*Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by positivity)) hY₀.le
      _ = (147*A^2/4)*(M:ℝ)^2*L^2*Y := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end WP.V5.CuspOpening
