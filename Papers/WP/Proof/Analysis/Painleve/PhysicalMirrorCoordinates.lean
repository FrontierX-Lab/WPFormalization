import Papers.WP.Proof.Analysis.Painleve.ScaledMirrorSolution
import Papers.WP.Proof.Analysis.Painleve.PainleveMirrorTransform

noncomputable section
namespace WP.Analysis.PainleveMirror

def scaledCoordinate (s : ℝ) (z₀ z : ℂ) : ℂ := (z - z₀) / (s : ℂ)

def physicalTheta (s : ℝ) (z₀ : ℂ) (W : ℂ → MirrorState) (z : ℂ) : ℂ :=
  (s : ℂ) * (W (scaledCoordinate s z₀ z)).1

def physicalXi (s : ℝ) (z₀ : ℂ) (W : ℂ → MirrorState) (z : ℂ) : ℂ :=
  (s : ℂ) ^ (-2 : ℤ) * (W (scaledCoordinate s z₀ z)).2

theorem scaledCoordinate_inverse (s : ℝ) (hs : s ≠ 0) (z₀ z : ℂ) :
    z₀ + (s : ℂ) * scaledCoordinate s z₀ z = z := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  unfold scaledCoordinate
  field_simp
  ring

theorem scaledCoordinate_mem {s : ℝ} (hs : 0 < s) {z₀ z : ℂ}
    (hz : z ∈ Metric.ball z₀ (4 * s)) : scaledCoordinate s z₀ z ∈ Metric.ball 0 4 := by
  rw [Metric.mem_ball, dist_zero_right, scaledCoordinate, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_lt_iff₀ hs]
  simpa [Metric.mem_ball, dist_eq_norm] using hz

theorem scaledCoordinate_hasDerivAt (s : ℝ) (z₀ z : ℂ) :
    HasDerivAt (scaledCoordinate s z₀) (s : ℂ)⁻¹ z := by
  convert ((hasDerivAt_id z).sub_const z₀).div_const (s : ℂ) using 1
  · funext w
    rfl
  · simp

theorem physicalTheta_analytic {s : ℝ} {z₀ z : ℂ} {W : ℂ → MirrorState}
    (hW : AnalyticAt ℂ W (scaledCoordinate s z₀ z)) :
    AnalyticAt ℂ (physicalTheta s z₀ W) z := by
  have hZ : AnalyticAt ℂ (scaledCoordinate s z₀) z := by unfold scaledCoordinate; fun_prop
  have hfst : AnalyticAt ℂ (fun w : MirrorState => w.1) (W (scaledCoordinate s z₀ z)) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  exact analyticAt_const.mul ((hfst.comp hW).comp hZ)

theorem physicalXi_analytic {s : ℝ} {z₀ z : ℂ} {W : ℂ → MirrorState}
    (hW : AnalyticAt ℂ W (scaledCoordinate s z₀ z)) :
    AnalyticAt ℂ (physicalXi s z₀ W) z := by
  have hZ : AnalyticAt ℂ (scaledCoordinate s z₀) z := by unfold scaledCoordinate; fun_prop
  have hsnd : AnalyticAt ℂ (fun w : MirrorState => w.2) (W (scaledCoordinate s z₀ z)) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  exact analyticAt_const.mul ((hsnd.comp hW).comp hZ)

theorem physicalTheta_hasDerivAt {s : ℝ} (hs : s ≠ 0) {z₀ z : ℂ} {W : ℂ → MirrorState}
    (hW : HasDerivAt W (scaledField s z₀ (scaledCoordinate s z₀ z, W (scaledCoordinate s z₀ z)))
      (scaledCoordinate s z₀ z)) :
    HasDerivAt (physicalTheta s z₀ W)
      (thetaField z (physicalTheta s z₀ W z) (physicalXi s z₀ W z)) z := by
  have hW₁ : HasDerivAt (fun Z => (W Z).1)
      (scaledField s z₀ (scaledCoordinate s z₀ z, W (scaledCoordinate s z₀ z))).1
      (scaledCoordinate s z₀ z) := hW.fst
  have h := (hW₁.comp z (scaledCoordinate_hasDerivAt s z₀ z)).const_mul (s : ℂ)
  rw [scaledField_eq_original s hs, scaledCoordinate_inverse s hs] at h
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  convert h using 1
  · funext w
    rfl
  · simp only [physicalTheta, physicalXi]
    field_simp

theorem physicalXi_hasDerivAt {s : ℝ} (hs : s ≠ 0) {z₀ z : ℂ} {W : ℂ → MirrorState}
    (hW : HasDerivAt W (scaledField s z₀ (scaledCoordinate s z₀ z, W (scaledCoordinate s z₀ z)))
      (scaledCoordinate s z₀ z)) :
    HasDerivAt (physicalXi s z₀ W)
      (xiField z (physicalTheta s z₀ W z) (physicalXi s z₀ W z)) z := by
  have hW₂ : HasDerivAt (fun Z => (W Z).2)
      (scaledField s z₀ (scaledCoordinate s z₀ z, W (scaledCoordinate s z₀ z))).2
      (scaledCoordinate s z₀ z) := hW.snd
  have h := (hW₂.comp z (scaledCoordinate_hasDerivAt s z₀ z)).const_mul ((s : ℂ) ^ (-2 : ℤ))
  rw [scaledField_eq_original s hs, scaledCoordinate_inverse s hs] at h
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  convert h using 1
  · funext w
    rfl
  · simp only [physicalTheta, physicalXi, zpow_neg, zpow_ofNat]
    field_simp

end WP.Analysis.PainleveMirror
