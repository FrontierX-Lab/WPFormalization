import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaCuspLift
import Papers.WP.Proof.Geometry.NormalSourceCuspFilling.Labels

/-! An actual smooth cutoff on the original finite-area quotient, supported
strictly inside the compact core at circumference b/2. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace WP.V5.Stage1.DenseCuspZero

open Set Filter _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Spectral.RelativeGeodesic WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.UniformCusps
open scoped UpperHalfPlane MatrixGroups

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

def circumferenceDepth (b : ℝ) : ℝ := Real.arsinh (b / 2)

theorem depth_pos {b : ℝ} (hb : 0 < b) : 0 < circumferenceDepth b :=
  Real.arsinh_pos_iff.mpr (by positivity)

theorem depth_lt_depth {a b : ℝ} (h : a < b) : circumferenceDepth a < circumferenceDepth b :=
  Real.sinh_lt_sinh.mp (by simp only [circumferenceDepth, Real.sinh_arsinh]; linarith)

theorem cusp_height_at_circumference (t b : ℝ) :
    cuspCutHeight t (circumferenceDepth b) = Real.log (|t| / b) := by
  simp only [cuspCutHeight, circumferenceDepth, Real.sinh_arsinh]
  rw [show 2 * (b / 2) = b by ring]

theorem uniformHeight_circumferenceDepth (b : ℝ) : uniformHeight (circumferenceDepth b) = b⁻¹ := by
  simp only [uniformHeight, circumferenceDepth, Real.sinh_arsinh, one_div]
  ring_nf

/-- All labelled normalized tails agree with the canonical geometric union
at every circumference. This identifies the cutoff with the form's atlas. -/
theorem source_core_eq_canonical {G : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry G n)
    (e : ℝ) (he : 0 < e) :
    let _ : DiscreteTopology C.lift.group := C.discrete
    let _ : IsCancelSMul C.lift.group ℍ := C.free
    uniformCore C e he = deepParabolicTruncation C.lift.group e := by
  dsimp only
  let := C.discrete
  let := C.free
  unfold uniformCore deepParabolicTruncation
  rw [parabolicThinPart_eq_cuspClassRegions]
  congr 1
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    rw [uniform_tail_range, ← sourceCuspEquiv_region C j e] at hj
    exact mem_iUnion.mpr ⟨sourceCuspEquiv C j, hj⟩
  · intro x hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    obtain ⟨j, rfl⟩ := (sourceCuspEquiv C).surjective c
    rw [sourceCuspEquiv_region C j e, ← uniform_tail_range C j e he] at hc
    exact mem_iUnion.mpr ⟨j, hc⟩

private theorem classRegion_height {e : ℝ} (he : 0 < e) (c : ParabolicCuspClass Γ) (z : ℍ) :
    z ∈ displacementRegion (cuspClassPrimitive Γ c).val e ↔
      cuspCutHeight (cuspClassShift Γ c) e < (cuspCoordinates (cuspClassFrame Γ c) z).2 :=
  displacementRegion_coordinate_height _ _ _ (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) e he z

private theorem tall_subset_outer {e d : ℝ} (he : 0 < e) (hd : 0 < d) (heq : e < 1 / 4)
    (c : ParabolicCuspClass Γ) (t : ℝ) (ht : cuspCutHeight (cuspClassShift Γ c) e < t)
    (htd : cuspCutHeight (cuspClassShift Γ c) d < t) :
    orbitCuspTall Γ e he heq c t ⊆ cuspClassRegionAt Γ d c := by
  intro x hx
  have houter := orbitCuspTall_subset Γ e he heq c ht hx
  rw [cuspClassRegionAt_representative] at houter
  obtain ⟨z, hz, rfl⟩ := houter
  obtain ⟨r, hr, hproj⟩ := hx
  have hzheight := (classRegion_height he c z).mp hz
  let p : AddCircle (cuspClassShift Γ c) × Ici (cuspCutHeight (cuspClassShift Γ c) e) :=
    (((cuspCoordinates (cuspClassFrame Γ c) z).1 : AddCircle (cuspClassShift Γ c)),
      ⟨(cuspCoordinates (cuspClassFrame Γ c) z).2, hzheight.le⟩)
  have hp : (orbitCuspTailChart Γ e he heq c p).val = OrbitSurface.projection Γ z :=
    orbitCuspTailChart_project Γ e he heq c z hzheight.le
  have hrp := (orbitCuspTailChart Γ e he heq c).injective (Subtype.ext (hproj.trans hp.symm))
  subst r
  rw [cuspClassRegionAt_representative]
  exact ⟨z, (classRegion_height hd c z).mpr (htd.trans_le hr), rfl⟩

private theorem compactCore_inside {d E : ℝ} (hd : 0 < d) (hdE : d < E)
    [Finite (ParabolicCuspClass Γ)] :
    deepParabolicTruncation Γ E ⊆ interior (deepParabolicTruncation Γ d) := by
  unfold deepParabolicTruncation
  rw [interior_compl, parabolicThinPart_eq_cuspClassRegions Γ d,
    parabolicThinPart_eq_cuspClassRegions Γ E, closure_iUnion_of_finite]
  apply compl_subset_compl.mpr
  apply iUnion_mono
  intro c
  rw [cuspClassRegionAt_representative Γ d, cuspClassRegionAt_representative Γ E,
    show closure (cuspRegion Γ d (cuspClassPrimitive Γ c).val) =
      closedDisplacementImage Γ (cuspClassPrimitive Γ c).val (2 * d) from
        closure_cuspRegion Γ _ _ _ (cuspClassFrame_form Γ c)
          (cuspClassShift_ne_zero Γ c) d hd]
  rintro x ⟨z, hz, rfl⟩
  refine ⟨z, ?_, rfl⟩
  change dist z ((cuspClassPrimitive Γ c).val • z) < 2 * E
  change dist z ((cuspClassPrimitive Γ c).val • z) ≤ 2 * d at hz
  linarith

private theorem exists_framed_width_constant (w : ℝ) (hw : 0 < w) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : SL(2, ℝ)) (h : ℝ) (z : ℍ),
      (z.im * testX (framedCuspLogCutoff A w h) (z.re, z.im)) ^ 2 +
        (z.im * testY (framedCuspLogCutoff A w h) (z.re, z.im)) ^ 2 ≤ B ^ 2 := by
  obtain ⟨b, hb, h⟩ := cuspLogCutoff_derivative_bound
  refine ⟨b / w, div_pos hb hw, fun A t z => ?_⟩
  rw [framedCuspLogCutoff_energy]
  obtain ⟨hx, hy⟩ := h w t ((A • z).re, (A • z).im) hw (A • z).im_pos
  rw [hx, mul_zero, zero_pow (by norm_num), zero_add, ← sq_abs]
  gcongr

/-- The cutoff on the same physical quotient is one off the circumference-b
cusps, has a genus-independent derivative bound supported in them, and
vanishes on a neighborhood of the entire circumference-b/2 boundary. -/
theorem exists_original_cusp_cutoff : ∃ B : ℝ, 0 < B ∧ ∀
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ],
    OrbitSurface.area Δ univ ≠ ⊤ → ∀ b : ℝ, 0 < b →
      b * Real.exp 1 < 2 * Real.sinh (1 / 4) →
    let T := parabolicThinPart Δ (circumferenceDepth b)
    let M := deepParabolicTruncation Δ (circumferenceDepth (b / 2))
    ∃ (χ : OrbitSurface Δ → ℝ) (q : Plane → ℝ),
      Continuous χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ EqOn χ (fun _ => 1) Tᶜ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ interior M ∧
      ContDiffOn ℝ (⊤ : ℕ∞) q upperPlane ∧
      (∀ z : ℍ, q (z.re, z.im) = χ (OrbitSurface.projection Δ z)) ∧
      ∀ z : ℍ, (z.im * testX q (z.re, z.im)) ^ 2 + (z.im * testY q (z.re, z.im)) ^ 2 ≤
        (T.indicator fun _ => B ^ 2) (OrbitSurface.projection Δ z) := by
  let w := Real.log 2 / 3
  have hw : 0 < w := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  obtain ⟨B, hB, hframe⟩ := exists_framed_width_constant w hw
  refine ⟨B, hB, ?_⟩
  intro Δ hdis hfree hf b hb hsmall
  dsimp only
  let e := circumferenceDepth (b * Real.exp (1 - w))
  let d := circumferenceDepth b
  let E := circumferenceDepth (b / Real.exp (2 * w))
  let D := circumferenceDepth (b / 2)
  let T := parabolicThinPart Δ d
  let : Finite (ParabolicCuspClass Δ) := finite_parabolicCuspClass Δ hf
  have he : 0 < e := depth_pos (mul_pos hb (Real.exp_pos _))
  have heq : e < 1 / 4 := by
    apply Real.sinh_lt_sinh.mp
    rw [show Real.sinh e = b * Real.exp (1 - w) / 2 by simp [e, circumferenceDepth]]
    have h := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (show 1 - w < 1 by linarith)) hb
    linarith
  have hd : 0 < d := depth_pos hb
  have hE : 0 < E := depth_pos (div_pos hb (Real.exp_pos _))
  have hD : 0 < D := depth_pos (div_pos hb (by norm_num))
  have hDE : D < E := by
    apply depth_lt_depth
    apply div_lt_div_of_pos_left hb (Real.exp_pos _)
    calc
      Real.exp (2 * w) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr (by
        dsimp [w]; linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)])
      _ = 2 := Real.exp_log (by norm_num)
  have hEe : E < e := by
    apply depth_lt_depth
    rw [div_lt_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add]
    apply lt_mul_of_one_lt_right hb
    apply Real.one_lt_exp_iff.mpr
    linarith
  let χ := orbitCuspCutoff Δ e he heq w 0
  let q := orbitCuspCutoffLift Δ e he heq w 0
  have height_start (c : ParabolicCuspClass Δ) :
      orbitCuspCutoffHeight Δ e c 0 = cuspCutHeight (cuspClassShift Δ c) d + w := by
    have hshift := abs_pos.mpr (cuspClassShift_ne_zero Δ c)
    simp only [orbitCuspCutoffHeight, Nat.cast_zero, add_zero, e, d, cusp_height_at_circumference]
    rw [div_mul_eq_div_div, Real.log_div (div_ne_zero hshift.ne' hb.ne') (Real.exp_ne_zero _), Real.log_exp]
    ring
  have height_end (c : ParabolicCuspClass Δ) :
      orbitCuspCutoffHeight Δ e c 0 + w = cuspCutHeight (cuspClassShift Δ c) E := by
    rw [height_start]
    have hshift := abs_pos.mpr (cuspClassShift_ne_zero Δ c)
    simp only [E, d, cusp_height_at_circumference]
    rw [div_div_eq_mul_div, show |cuspClassShift Δ c| * Real.exp (2 * w) / b =
        (|cuspClassShift Δ c| / b) * Real.exp (2 * w) by ring,
      Real.log_mul (div_ne_zero hshift.ne' hb.ne') (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hTall : (⋃ c, orbitCuspTall Δ e he heq c (orbitCuspCutoffHeight Δ e c 0)) ⊆ T := by
    rw [show T = parabolicThinPart Δ d from rfl, parabolicThinPart_eq_cuspClassRegions]
    apply iUnion_mono
    intro c
    apply tall_subset_outer he hd heq c
    · unfold orbitCuspCutoffHeight
      simp
    · rw [height_start]
      linarith
  have hsupport : tsupport χ ⊆ deepParabolicTruncation Δ E := by
    apply closure_minimal _ (WP.Geometry.HyperbolicCompactCore.isOpen_parabolicThinPart Δ E).isClosed_compl
    intro x hx
    by_contra hxK
    have hxTail : x ∈ parabolicThinPart Δ E := not_not.mp hxK
    rw [parabolicThinPart_eq_cuspClassRegions] at hxTail
    obtain ⟨c, hc⟩ := mem_iUnion.mp hxTail
    rw [cuspClassRegionAt_representative] at hc
    obtain ⟨z, hz, rfl⟩ := hc
    have hz' := (classRegion_height hE c z).mp hz
    have hzE : z ∈ displacementRegion (cuspClassPrimitive Δ c).val e := by
      change dist z ((cuspClassPrimitive Δ c).val • z) < 2 * e
      change dist z ((cuspClassPrimitive Δ c).val • z) < 2 * E at hz
      linarith
    apply hx
    exact orbitCuspCutoff_zero_above Δ e he heq w hw 0 c z hzE ((height_end c).trans_le hz'.le)
  refine ⟨χ, q, continuous_orbitCuspCutoff Δ e he heq w hw 0,
    orbitCuspCutoff_bounds Δ e he heq w 0, ?_, ?_, hsupport.trans (compactCore_inside hD hDE),
    orbitCuspCutoffLift_contDiffOn Δ e he heq w hw 0,
    orbitCuspCutoffLift_coords Δ e he heq w 0, ?_⟩
  · intro x hx
    exact orbitCuspCutoff_eq_one_off_tall Δ e he heq w hw 0 x fun h => hx (hTall h)
  · exact (isCompact_deepParabolicTruncation Δ hf E hE).of_isClosed_subset isClosed_closure hsupport
  · intro z
    by_cases hz : OrbitSurface.projection Δ z ∈ T
    · rw [indicator_of_mem hz]
      exact orbitCuspCutoffLift_energy_le_of_frame_bound Δ e he heq w hw (B ^ 2) (sq_nonneg B) hframe 0 z
    · rw [indicator_of_notMem hz]
      have hzero := orbitCuspCutoffLift_deriv_zero_off_tall Δ e he heq w hw 0 z (fun h => hz (hTall h))
      simp [q, hzero.1, hzero.2]

end WP.V5.Stage1.DenseCuspZero
