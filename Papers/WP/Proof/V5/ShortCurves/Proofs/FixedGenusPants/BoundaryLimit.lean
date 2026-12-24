import Papers.WP.Proof.External.Classical.FixedGenusBoundedBoundary
import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedPants.BoxIntegral

/-! The independently published fixed-genus bounded-boundary limit is
integrated on the ORIGINAL finite physical length box, including all genera.
No growing-genus profile theorem or statistical result is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
namespace WP.V5.Stage1.HTMoments
open WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows WP.V5.Task2.ShortCurves
open WP.V5.Stage1.FixedPants Set Filter MeasureTheory
open scoped Topology Classical

lemma active_eq_extend {r m : ℕ} (hr : r ≤ m) (x : Fin r → ℝ) :
    activeBoundaryLengths hr x = extendBoundaryLengths m x := by
  funext i
  change activeBoundaryLengths hr x i =
    (if h : i.val < r then x ⟨i.val,h⟩ else 0)
  by_cases hi : i.val < r
  · let j : Fin r := ⟨i.val,hi⟩
    have he : Fin.castLE hr j = i := Fin.ext rfl
    rw [dite_eq_left hi]
    change activeBoundaryLengths hr x i = x j
    exact (congrArg (activeBoundaryLengths hr x) he.symm).trans (activeBoundaryLengths_apply hr x j)
  · rw [activeBoundaryLengths_eq_zero hr x i (by omega)]
    rw [dite_eq_right hi]

lemma fixed_genus_box_integral_limit (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g r : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun n : ℕ =>
      weightedBoxIntegral P g (r+n) r (by omega) L / volumeModel P g (r+n))
      atTop (𝓝 ((pantsBoundaryMass WP.y₀ L/2)^r)) := by
  have hY : WP.y₀ ∈ Icc (0:ℝ) WP.y₀ := ⟨WP.y₀_pos.le,le_rfl⟩
  let A := (L^2/2)^r
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / (2*(A+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N,hN,hbox⟩ := WP.Geometry.Classical.fixed_genus_bounded_boundary P G g r L hL δ hδ
  refine ⟨N,?_⟩
  intro n hn
  have hs : WP.Stable g (r+n) := by unfold WP.Stable; omega
  have hc : cuspVolume G g (r+n) = WP.volumeModel P g (r+n) :=
    WP.Geometry.cuspVolume_eq_volumeModel P G g (r+n) hs
  let f : (Fin r → ℝ) → ℝ := fun x =>
    (WP.boundaryVolumeModel P g (r+n) (activeBoundaryLengths (by omega) x) * ∏ i, x i) /
      WP.volumeModel P g (r+n) -
        ∏ i, (x i*WP.boundaryFactor WP.y₀ (x i))
  have hi : Integrable f (pantsBoxMeasure r L) :=
    ((weightedBoxIntegral_integrable P g (r+n) r (by omega) L).div_const _).sub
      (weighted_profile_integrable r WP.y₀ L hY)
  have herr : ∀ᵐ x ∂pantsBoxMeasure r L, ‖f x‖ ≤ δ * ∏ i, x i := by
    filter_upwards [pantsBoxMeasure_ae_mem r L] with x hx
    have hb := hbox n hn x (fun i => hx i)
    rw [← active_eq_extend (show r ≤ r+n by omega) x,
      WP.Geometry.wpVolume_eq_boundaryVolumeModel P G g (r+n) _ hs
        (activeBoundaryLengths_nonneg _ x (fun i => (hx i).1)), hc] at hb
    have hw : 0 ≤ ∏ i, x i := Finset.prod_nonneg (fun i _ => (hx i).1)
    have he : f x =
        (WP.boundaryVolumeModel P g (r+n) (activeBoundaryLengths (by omega) x) /
          WP.volumeModel P g (r+n) - ∏ i, WP.boundaryFactor WP.y₀ (x i)) * ∏ i, x i := by
      dsimp [f]
      rw [Finset.prod_mul_distrib]
      ring
    rw [Real.norm_eq_abs, he, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right hb hw
  have hb := norm_integral_le_of_norm_le
    ((pantsBoxMeasure_integrable_continuous r L (fun x => ∏ i, x i) (by fun_prop)).const_mul δ) herr
  have hf : (∫ x, f x ∂pantsBoxMeasure r L) =
      weightedBoxIntegral P g (r+n) r (by omega) L / WP.volumeModel P g (r+n) -
        (pantsBoundaryMass WP.y₀ L/2)^r := by
    rw [integral_sub ((weightedBoxIntegral_integrable P g (r+n) r (by omega) L).div_const _)
      (weighted_profile_integrable r WP.y₀ L hY)]
    rw [pants_profile_box_integral r WP.y₀ L hL]
    simp only [weightedBoxIntegral, integral_div]
  rw [hf, integral_const_mul, pantsBoxMeasure_integral_weight r L hL] at hb
  rw [Real.dist_eq]
  change |weightedBoxIntegral P g (r+n) r _ L / WP.volumeModel P g (r+n) -
    (pantsBoundaryMass WP.y₀ L/2)^r| < ε
  apply hb.trans_lt
  dsimp [δ]
  change ε / (2*(A+1))*A < ε
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : 0 < 2*(A+1))).mpr
  nlinarith

end WP.V5.Stage1.HTMoments
