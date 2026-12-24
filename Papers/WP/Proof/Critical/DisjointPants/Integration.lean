import Papers.WP.Proof.Critical.DisjointPants.Tuples
import Papers.WP.Proof.RandomGeometry.PantsOrderedMoments
import Papers.WP.Proof.Volumes.ClosedVolumePositivity
import Papers.WP.Proof.Volumes.DiagonalCuspIncrement

noncomputable section
set_option maxHeartbeats 0
set_option linter.style.haveILetI false
universe u v w z
namespace WP.V5.Critical.DisjointPants
open WP WP.External WP.RandomGeometry MeasureTheory
open scoped ENNReal
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n r : ℕ}

include MI in
lemma windowCount_measurable (hg : 1 ≤ g) (hr : 0 < r) (L : ℝ)
    (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (hIL : ∀ i, I i ⊆ Set.Icc 0 L) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => (windowCount T X L I : ℝ≥0∞)) := by
  have hm : Measurable (fun X : G.Moduli g n (fun _=>0) =>
      ∑ o : PantsStarOrbit T g n r,T.orbitSum o.val (pantsWindowTest I) X) := by
    apply Finset.measurable_sum
    intro o _
    exact MI.orbitSum_measurable o.val _ (pantsWindowTest_measurable I hI)
  convert hm using 1
  funext X
  simpa only [tsum_fintype] using (orbitSum_eq_count T hg hr X L I hIL).symm

lemma volume_pos (P : PsiTheory) (g n : ℕ) (hg : 2 ≤ g) : 0 < volumeModel P g n :=
  diagonal_volume_pos_from_closed P g hg (WP.V5.Stage1.ShortTight.volumeModel_closed_pos P g hg) n

lemma probability_all_cusps (G : WeilPeterssonGeometry.{u,v} P) (g n : ℕ) (hg : 2 ≤ g) :
    IsProbabilityMeasure (wpProbability G g n) := by
  apply wpProbability_isProbabilityMeasure G g n (by unfold Stable; omega)
  intro he
  have hv := Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)
  have hp := volume_pos P g n hg
  simp only [cuspVolume,wpVolume,he,ENNReal.toReal_zero] at hv
  linarith

include MI in
/-- Exact ordered-disjoint waist integration at arbitrary bounded physical
lengths, with all cusp labels and no factorial-order divisor. -/
lemma windowCount_probability_lintegral (hg : 3 ≤ g) (hn : 2*r ≤ n)
    (L : ℝ) (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (hIL : ∀ i, I i ⊆ Set.Icc 0 L) :
    (∫⁻ X : G.Moduli g n (fun _ => 0), (windowCount T X L I : ℝ≥0∞)
      ∂wpProbability G g n) =
    ENNReal.ofReal (((n.descFactorial (2*r) : ℝ)/((2:ℝ)^r * volumeModel P g n)) *
      pantsWindowVolumeIntegral P g (n-r) r (show r ≤ n-r by omega) I) := by
  by_cases hr : r = 0
  · subst r
    letI := probability_all_cusps G g n (by omega)
    simp_rw [windowCount_zero T]
    simp only [Nat.cast_one,Nat.sub_zero]
    rw [lintegral_one,measure_univ,pantsWindowVolumeIntegral_zero P g n]
    simp only [Nat.mul_zero,Nat.descFactorial_zero,Nat.cast_one,pow_zero,one_mul,
      one_div]
    rw [inv_mul_cancel₀ (volume_pos P g n (by omega)).ne',ENNReal.ofReal_one]
  · have hgn : (g,n) ≠ (2,0) := by
      intro h
      have := congrArg Prod.fst h
      change g=2 at this
      omega
    have he : (∫⁻ X : G.Moduli g n (fun _ => 0), (windowCount T X L I : ℝ≥0∞)
        ∂wpProbability G g n) =
      (G.wpMeasure g n (fun _ => 0) Set.univ)⁻¹ *
      (Fintype.card (PantsStarOrbit T g n r) : ℝ≥0∞) *
      (∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
        pantsWindowTest I x * ENNReal.ofReal
          (boundaryVolumeModel P g (n-r) (activeBoundaryLengths (show r ≤ n-r by omega) x)) *
          ∏i, ENNReal.ofReal (x i)) := by
      rw [wpProbability,lintegral_smul_measure]
      simp only [smul_eq_mul,mul_assoc]
      congr 1
      calc
        _ = ∫⁻ X, ∑' o : PantsStarOrbit T g n r, T.orbitSum o.val (pantsWindowTest I) X
            ∂G.wpMeasure g n (fun _ => 0) := by
          apply lintegral_congr
          intro X
          exact (orbitSum_eq_count T (by omega) (by omega) X L I hIL).symm
        _ = ∑' o : PantsStarOrbit T g n r,
            ∫⁻ X, T.orbitSum o.val (pantsWindowTest I) X ∂G.wpMeasure g n (fun _ => 0) :=
          lintegral_tsum (fun o => (MI.orbitSum_measurable o.val _
            (pantsWindowTest_measurable I hI)).aemeasurable)
        _ = _ := by
          simp_rw [pantsStarOrbit_test_lintegral T MI (by omega) hn _ hgn _
            (pantsWindowTest_measurable I hI)]
          rw [tsum_fintype]
          simp [mul_assoc]
    have hm : G.wpMeasure g n (fun _ => 0) Set.univ = ENNReal.ofReal (volumeModel P g n) := by
      rw [← Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)]
      exact (ENNReal.ofReal_toReal (G.finite_volume g n _ (by unfold Stable; omega) (by simp))).symm
    have hi : (∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
      pantsWindowTest I x * ENNReal.ofReal
        (boundaryVolumeModel P g (n-r) (activeBoundaryLengths (show r ≤ n-r by omega) x)) *
        ∏i, ENNReal.ofReal (x i)) =
        ENNReal.ofReal (pantsWindowVolumeIntegral P g (n-r) r (show r ≤ n-r by omega) I) := by
      rw [pants_window_orthant_lintegral P g (n-r) r _ I hI (fun i x hx => (hIL i hx).1)]
      have hc : Continuous (fun x : Fin r → ℝ =>
        boundaryVolumeModel P g (n-r) (activeBoundaryLengths (show r ≤ n-r by omega) x) *
          ∏i,x i) := by
        have hb : Continuous (boundaryVolumeModel P g (n-r)) := by
          unfold boundaryVolumeModel
          fun_prop
        exact (hb.comp (activeBoundaryLengths_continuous _)).mul (by fun_prop)
      have hf : IntegrableOn (fun x : Fin r → ℝ =>
        boundaryVolumeModel P g (n-r) (activeBoundaryLengths (show r ≤ n-r by omega) x) *
          ∏i,x i) {x | ∀i,x i∈I i} :=
        hc.integrableOn_Icc.mono_set (fun x hx =>
          ⟨fun i => (hIL i (hx i)).1,fun i => (hIL i (hx i)).2⟩)
      have hnon : 0 ≤ᵐ[volume.restrict {x : Fin r → ℝ | ∀i,x i∈I i}]
          (fun x => boundaryVolumeModel P g (n-r) (activeBoundaryLengths (show r ≤ n-r by omega) x) *
            ∏i,x i) := by
        filter_upwards [ae_restrict_mem (pants_window_set_measurable I hI)] with x hx
        have hx0 : ∀i,0≤x i := fun i => (hIL i (hx i)).1
        have hv : 0 ≤ boundaryVolumeModel P g (n-r) (activeBoundaryLengths (show r ≤ n-r by omega) x) := by
          rw [←Geometry.wpVolume_eq_boundaryVolumeModel P G g (n-r) _
            (by unfold Stable;omega) (activeBoundaryLengths_nonneg _ x hx0)]
          exact ENNReal.toReal_nonneg
        exact mul_nonneg hv (Finset.prod_nonneg (fun i _ => hx0 i))
      unfold pantsWindowVolumeIntegral
      rw [ofReal_integral_eq_lintegral_ofReal hf hnon]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (pants_window_set_measurable I hI)] with x hx
      have hx0 : ∀i,0≤x i := fun i => (hIL i (hx i)).1
      rw [mul_comm (boundaryVolumeModel P g (n-r) _),
        ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => hx0 i)),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hx0 i),mul_comm]
    have hcf : (Fintype.card (PantsStarOrbit T g n r) : ℝ≥0∞) =
        ENNReal.ofReal ((n.descFactorial (2*r):ℝ)/(2:ℝ)^r) := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity),
        pantsStarOrbit_card_real G H T g n r (by omega)]
    rw [he,hi,hm,hcf,← ENNReal.ofReal_inv_of_pos (volume_pos P g n (by omega)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (volume_pos P g n (by omega)).le),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (volume_pos P g n (by omega)).le)
        (by positivity))]
    congr 1
    ring

end WP.V5.Critical.DisjointPants
