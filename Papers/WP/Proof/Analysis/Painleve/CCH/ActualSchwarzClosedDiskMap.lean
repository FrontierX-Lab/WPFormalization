import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCompactifiedSchwarzBoundary
import Math.Geometry.HyperbolicCayley
import Mathlib.Topology.MetricSpace.Lipschitz

/-! The actual global Schwarz quotient on the genuine closed Cayley disk.
The extension agrees with the incoming real trace, including the two degenerate
fibers. Its value at the Cayley pole is supplied by the uniform whole-H limit. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveGlobalUnivalence
open Complex Set Filter Metric
open PainleveGlobalPeriods PainleveUnboundedSchwarz PainleveSchwarzMiddle
open PainleveNativeElliptic PainleveOriginalSchwarz PainleveNote9FullDomain
open WP.Geometry.HyperbolicBoundary
open scoped Topology OnePoint

abbrev ClosedUpperHalfPlane := {s : ℂ // 0 ≤ s.im}

def closedUpperSchwarz (s : ClosedUpperHalfPlane) : ℂ :=
  if 0 < s.val.im then globalOriginalSchwarz s else realSchwarzBoundary s.val.re

lemma closedUpperSchwarz_interior (s : ClosedUpperHalfPlane) (hs : 0 < s.val.im) :
    closedUpperSchwarz s = globalOriginalSchwarz s := by
  simp only [closedUpperSchwarz, ite_eq_left hs]

lemma closedUpper_real (s : ClosedUpperHalfPlane) (hs : ¬0 < s.val.im) :
    (s : ℂ) = (s.val.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    exact le_antisymm (not_lt.mp hs) s.property

lemma closedUpperSchwarz_real (x : ℝ) :
    closedUpperSchwarz ⟨(x : ℂ), by simp⟩ = realSchwarzBoundary x := by
  simp [closedUpperSchwarz]

lemma closedUpperSchwarz_norm_sub_le (s t : ClosedUpperHalfPlane) :
    ‖closedUpperSchwarz s - closedUpperSchwarz t‖ ≤
      boundaryLipschitzConstant * ‖(s : ℂ) - (t : ℂ)‖ := by
  by_cases hs : 0 < s.val.im <;> by_cases ht : 0 < t.val.im
  · simpa only [closedUpperSchwarz_interior s hs,
      closedUpperSchwarz_interior t ht] using globalSchwarz_norm_sub_le hs ht
  · rw [closedUpperSchwarz_interior s hs, closedUpperSchwarz, ite_eq_right ht,
      closedUpper_real t ht]
    exact globalSchwarz_to_real_trace hs t.val.re
  · rw [closedUpperSchwarz_interior t ht, closedUpperSchwarz, ite_eq_right hs,
      norm_sub_rev, closedUpper_real s hs, norm_sub_rev (s.val.re : ℂ)]
    exact globalSchwarz_to_real_trace ht s.val.re
  · rw [closedUpperSchwarz, ite_eq_right hs, closedUpperSchwarz, ite_eq_right ht,
      closedUpper_real s hs, closedUpper_real t ht, ← Complex.ofReal_sub, norm_real]
    exact realSchwarzBoundary_norm_sub_le s.val.re t.val.re

lemma closedUpperSchwarz_lipschitz :
    LipschitzWith ⟨boundaryLipschitzConstant, boundaryLipschitzConstant_pos.le⟩
      closedUpperSchwarz := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  change dist (closedUpperSchwarz s) (closedUpperSchwarz t) ≤
    boundaryLipschitzConstant * dist s t
  simpa only [dist_eq_norm, Subtype.dist_eq] using closedUpperSchwarz_norm_sub_le s t

lemma closedUpperSchwarz_continuous : Continuous closedUpperSchwarz :=
  closedUpperSchwarz_lipschitz.continuous

lemma closedUpperSchwarz_infinity_uniform (e : ℝ) (he : 0 < e) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : ClosedUpperHalfPlane,
      R ≤ ‖(s : ℂ)‖ → ‖closedUpperSchwarz s - infinitySchwarzValue‖ < e := by
  obtain ⟨R, hR, hb⟩ := globalOriginalSchwarz_infinity_uniform (e / 2) (by positivity)
  refine ⟨R, hR, fun s hs => ?_⟩
  by_cases hp : 0 < s.val.im
  · rw [closedUpperSchwarz_interior s hp]
    exact (hb s hp hs).trans (by linarith)
  · have hx : R ≤ |s.val.re| := by
      calc R ≤ ‖(s : ℂ)‖ := hs
           _ = ‖(s.val.re : ℂ)‖ := congrArg norm (closedUpper_real s hp)
           _ = |s.val.re| := by simp
    have hl := ((realSchwarzBoundary_upper_trace s.val.re).comp
      (middleVertical_upper s.val.re)).sub (tendsto_const_nhds (x := infinitySchwarzValue))
    have hle : ‖realSchwarzBoundary s.val.re - infinitySchwarzValue‖ ≤ e / 2 := by
      apply le_of_tendsto hl.norm
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hb _ (upperHorizontal_mem s.val.re hy)
        (hx.trans (by simpa using
          abs_re_le_norm ((s.val.re : ℂ) + I * (y : ℂ))))).le
    simpa only [closedUpperSchwarz, ite_eq_right hp] using hle.trans_lt (by linarith)

lemma inverseCayley_im_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) :
    0 ≤ (inverseCayley w).im := by
  rw [inverseCayley_im]
  apply div_nonneg
  · rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  · exact Complex.normSq_nonneg _

lemma inverseCayley_im_zero {w : ℂ} (hw : ‖w‖ = 1) :
    (inverseCayley w).im = 0 := by
  rw [inverseCayley_im, Complex.normSq_eq_norm_sq, hw]
  norm_num

lemma realCayley_denominator (x : ℝ) : (x : ℂ) + I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

def realCayley (x : ℝ) : sphere (0 : ℂ) 1 :=
  ⟨((x : ℂ) - I) / ((x : ℂ) + I), by
    rw [mem_sphere, dist_zero_right, norm_div]
    have hn : ‖(x : ℂ) - I‖ = ‖(x : ℂ) + I‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
    rw [hn, div_self (norm_ne_zero_iff.mpr (realCayley_denominator x))]⟩

lemma realCayley_ne_one (x : ℝ) : (realCayley x : ℂ) ≠ 1 := by
  intro h
  have he := (div_eq_iff (realCayley_denominator x)).mp h
  have hi := congrArg Complex.im he
  norm_num at hi

lemma inverseCayley_realCayley (x : ℝ) :
    inverseCayley (realCayley x) = (x : ℂ) := by
  have hd := realCayley_denominator x
  have hn : (1 : ℂ) - (realCayley x : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (realCayley_ne_one x).symm
  unfold inverseCayley
  change I * (1 + ((x : ℂ) - I) / ((x : ℂ) + I)) /
    (1 - ((x : ℂ) - I) / ((x : ℂ) + I)) = (x : ℂ)
  field_simp [hd]
  ring

lemma realCayley_continuous : Continuous realCayley := by
  apply Continuous.subtype_mk
  exact (Complex.continuous_ofReal.sub continuous_const).div
    (Complex.continuous_ofReal.add continuous_const) realCayley_denominator

lemma realCayley_isEmbedding : Topology.IsEmbedding realCayley := by
  let f : ℝ → {z : sphere (0 : ℂ) 1 // (z : ℂ) ≠ 1} :=
    fun x => ⟨realCayley x, realCayley_ne_one x⟩
  let g : {z : sphere (0 : ℂ) 1 // (z : ℂ) ≠ 1} → ℝ :=
    fun z => (inverseCayley z.val).re
  have hf : Continuous f := realCayley_continuous.subtype_mk _
  have hg : Continuous g := by
    apply Complex.continuous_re.comp
    exact (continuous_const.mul (continuous_const.add
      (continuous_subtype_val.comp continuous_subtype_val))).div
      (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val))
      (fun z => sub_ne_zero.mpr z.property.symm)
  have hi : Function.LeftInverse g f := by
    intro x
    exact congrArg Complex.re (inverseCayley_realCayley x)
  exact Topology.IsEmbedding.subtypeVal.comp (hi.isEmbedding hg hf)

lemma realCayley_range : range realCayley = {(⟨1, by simp⟩ : sphere (0 : ℂ) 1)}ᶜ := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩ h
    exact realCayley_ne_one x (congrArg Subtype.val (mem_singleton_iff.mp h))
  · intro hw
    have hn : (1 : ℂ) - (w : ℂ) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      exact hw (Subtype.ext h.symm)
    have hnorm : ‖(w : ℂ)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using w.property
    have hr : ((inverseCayley w).re : ℂ) = inverseCayley w := by
      apply Complex.ext
      · simp
      · simpa using (inverseCayley_im_zero hnorm).symm
    refine ⟨(inverseCayley w).re, ?_⟩
    apply Subtype.ext
    change (((inverseCayley w).re : ℂ) - I) /
      (((inverseCayley w).re : ℂ) + I) = (w : ℂ)
    rw [hr]
    unfold inverseCayley
    field_simp [hn]
    ring

def boundaryCayleyHomeomorph : OnePoint ℝ ≃ₜ sphere (0 : ℂ) 1 :=
  OnePoint.equivOfIsEmbeddingOfRangeEq ⟨1, by simp⟩ realCayley
    realCayley_isEmbedding realCayley_range

@[simp] lemma boundaryCayleyHomeomorph_coe (x : ℝ) :
    boundaryCayleyHomeomorph (x : OnePoint ℝ) = realCayley x := rfl

@[simp] lemma boundaryCayleyHomeomorph_infty :
    (boundaryCayleyHomeomorph ∞ : ℂ) = 1 := rfl

def inverseCayleyClosed (w : closedBall (0 : ℂ) 1) : ClosedUpperHalfPlane :=
  ⟨inverseCayley w, inverseCayley_im_nonneg
    (by simpa only [mem_closedBall, dist_zero_right] using w.property)⟩

def actualClosedDiskValue (w : closedBall (0 : ℂ) 1) : ℂ :=
  if (w : ℂ) = 1 then infinitySchwarzValue else closedUpperSchwarz (inverseCayleyClosed w)

lemma actualClosedDiskValue_ne_one {w : closedBall (0 : ℂ) 1} (hw : (w : ℂ) ≠ 1) :
    actualClosedDiskValue w = closedUpperSchwarz (inverseCayleyClosed w) := by
  simp only [actualClosedDiskValue, ite_eq_right hw]

lemma actualClosedDiskValue_one (w : closedBall (0 : ℂ) 1) (h : (w : ℂ) = 1) :
    actualClosedDiskValue w = infinitySchwarzValue := by
  simp only [actualClosedDiskValue, ite_eq_left h]

lemma actualClosedDiskValue_interior {w : closedBall (0 : ℂ) 1} (hw : ‖(w : ℂ)‖ < 1) :
    actualClosedDiskValue w = globalOriginalSchwarz (inverseCayley w) := by
  have hn : (w : ℂ) ≠ 1 := by
    intro h
    exact (lt_irrefl (1 : ℝ)) (by simpa only [h, norm_one] using hw)
  rw [actualClosedDiskValue_ne_one hn]
  exact closedUpperSchwarz_interior _ (inverseCayley_im_pos w hw)

lemma inverseCayleyClosed_continuousAt {w : closedBall (0 : ℂ) 1} (hw : (w : ℂ) ≠ 1) :
    ContinuousAt inverseCayleyClosed w := by
  apply tendsto_subtype_rng.mpr
  exact (continuousAt_const.mul (continuousAt_const.add
    continuous_subtype_val.continuousAt)).div
    (continuousAt_const.sub continuous_subtype_val.continuousAt) (sub_ne_zero.mpr hw.symm)

lemma actualClosedDiskValue_continuousAt_ne_one {w : closedBall (0 : ℂ) 1}
    (hw : (w : ℂ) ≠ 1) : ContinuousAt actualClosedDiskValue w := by
  apply (closedUpperSchwarz_continuous.continuousAt.comp
    (inverseCayleyClosed_continuousAt hw)).congr
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (eventually_ne_nhds hw)] with z hz
  exact (actualClosedDiskValue_ne_one hz).symm

lemma inverseCayley_large {w : ℂ} (hw : w ≠ 1) {R : ℝ} (hR : 0 < R)
    (hd : ‖w - 1‖ < min 1 (1 / (R + 1))) : R ≤ ‖inverseCayley w‖ := by
  have hn : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hd0 : 0 < ‖1 - w‖ := norm_pos_iff.mpr hn
  have hd1 : ‖1 - w‖ < 1 := by simpa only [norm_sub_rev] using hd.trans_le (min_le_left _ _)
  have hdR : ‖1 - w‖ < 1 / (R + 1) := by
    simpa only [norm_sub_rev] using hd.trans_le (min_le_right _ _)
  have hnum : 1 ≤ ‖1 + w‖ := by
    have he : (1 + w : ℂ) + (1 - w) = 2 := by ring
    have ht := norm_add_le (1 + w) (1 - w)
    rw [he] at ht
    norm_num at ht
    linarith
  have hmul : R * ‖1 - w‖ < 1 := by
    have hh := (lt_div_iff₀ (by linarith : 0 < R + 1)).mp hdR
    nlinarith
  rw [inverseCayley, norm_div, norm_mul, norm_I, one_mul]
  exact ((le_div_iff₀ hd0).mpr (hmul.le.trans hnum))

lemma actualClosedDiskValue_continuousAt_one {w : closedBall (0 : ℂ) 1}
    (hw : (w : ℂ) = 1) : ContinuousAt actualClosedDiskValue w := by
  rw [Metric.continuousAt_iff]
  intro e he
  obtain ⟨R, hR, hb⟩ := closedUpperSchwarz_infinity_uniform e he
  refine ⟨min 1 (1 / (R + 1)), lt_min (by norm_num) (by positivity), fun z hz => ?_⟩
  rw [actualClosedDiskValue_one w hw]
  by_cases hn : (z : ℂ) = 1
  · rw [actualClosedDiskValue_one z hn, dist_self]
    exact he
  · rw [actualClosedDiskValue_ne_one hn, dist_eq_norm]
    exact hb _ (inverseCayley_large hn hR (by
      simpa only [Subtype.dist_eq, dist_eq_norm, hw] using hz))

theorem actualClosedDiskValue_continuous : Continuous actualClosedDiskValue := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : (w : ℂ) = 1
  · exact actualClosedDiskValue_continuousAt_one hw
  · exact actualClosedDiskValue_continuousAt_ne_one hw

/-- The genuine quotient's continuous Cayley compactification, not a chosen filling. -/
def actualClosedDiskMap : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨actualClosedDiskValue, actualClosedDiskValue_continuous⟩

def actualDiskBoundary : sphere (0 : ℂ) 1 ≃ₜ originalSchwarzCurve :=
  boundaryCayleyHomeomorph.symm.trans actualBoundaryHomeomorph

theorem actualClosedDiskMap_boundary_coe (x : ℝ) :
    actualClosedDiskMap ⟨realCayley x, by
      simpa only [mem_closedBall, mem_sphere, dist_zero_right] using
        (realCayley x).property.le⟩ = realSchwarzBoundary x := by
  change actualClosedDiskValue _ = _
  rw [actualClosedDiskValue_ne_one (realCayley_ne_one x)]
  have hv : inverseCayleyClosed ⟨realCayley x, by
      simpa only [mem_closedBall, mem_sphere, dist_zero_right] using
        (realCayley x).property.le⟩ = (⟨(x : ℂ), by simp⟩ : ClosedUpperHalfPlane) := by
    apply Subtype.ext
    exact inverseCayley_realCayley x
  rw [hv, closedUpperSchwarz_real]

theorem actualClosedDiskMap_boundary (z : sphere (0 : ℂ) 1) :
    actualClosedDiskMap ⟨z, by
      simpa only [mem_closedBall, mem_sphere, dist_zero_right] using z.property.le⟩ =
      (actualDiskBoundary z : ℂ) := by
  obtain ⟨p, rfl⟩ := boundaryCayleyHomeomorph.surjective z
  change actualClosedDiskValue _ =
    (actualBoundaryHomeomorph (boundaryCayleyHomeomorph.symm
      (boundaryCayleyHomeomorph p)) : ℂ)
  rw [boundaryCayleyHomeomorph.symm_apply_apply]
  induction p using OnePoint.rec with
  | infty => exact actualClosedDiskValue_one _ rfl
  | coe x => exact actualClosedDiskMap_boundary_coe x

end WP.Analysis.PainleveGlobalUnivalence
