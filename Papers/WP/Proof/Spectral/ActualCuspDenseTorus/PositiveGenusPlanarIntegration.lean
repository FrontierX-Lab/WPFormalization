import Papers.WP.Proof.Spectral.ActualCuspDenseTorus.PositiveGenusOneEdgeCut
import Papers.WP.Proof.Geometry.SimpleSmallWaist.PlanarWeights

/-! Exact same-catalog planar MI at every positive genus, including the
intact-torus endpoint, in the original orbifold component-volume convention. -/
noncomputable section
universe u v w a
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseTorus
open WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include MI

lemma positive_genus_one_edge_orbit_integral {g n k : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hk : 2 ≤ k) (o : GeneralPlanarStarOrbit T g n 1 (fun _ => k))
    (F : (Fin 1 → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, T.orbitSum o.val F X ∂G.wpMeasure g n (fun _ => 0)) =
      generalPlanarStarOrthantIntegral P g n 1 (fun _ => k) F := by
  rw [MI.orbit_integral o.val (by unfold Stable; omega)
    (by intro h; cases Prod.mk.inj h; omega)
    (by intro h; cases Prod.mk.inj h; omega) F hF,
    positive_genus_one_edge_coefficient T hg, one_mul]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (pants_orthant_measurable 1)] with x hx
  rw [positive_genus_one_edge_volume_product T hg hk o x hx]

lemma positive_genus_one_edge_window_integral {g n k : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hk : 2 ≤ k) (F : (Fin 1 → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, generalPlanarStarWindowSum T g n 1 (fun _ => k) F X
      ∂wpProbability G g n) =
      (G.wpMeasure g n (fun _ => 0) univ)⁻¹ *
        (Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _ => k)) : ℝ≥0∞) *
          generalPlanarStarOrthantIntegral P g n 1 (fun _ => k) F := by
  have hw : (∫⁻ X, generalPlanarStarWindowSum T g n 1 (fun _ => k) F X
      ∂G.wpMeasure g n (fun _ => 0)) =
      (Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _ => k)) : ℝ≥0∞) *
        generalPlanarStarOrthantIntegral P g n 1 (fun _ => k) F := by
    calc
      _ = ∑' o : GeneralPlanarStarOrbit T g n 1 (fun _ => k),
          ∫⁻ X, T.orbitSum o.val F X ∂G.wpMeasure g n (fun _ => 0) :=
        lintegral_tsum (fun o => (MI.orbitSum_measurable o.val F hF).aemeasurable)
      _ = ∑' _ : GeneralPlanarStarOrbit T g n 1 (fun _ => k),
          generalPlanarStarOrthantIntegral P g n 1 (fun _ => k) F := by
        apply tsum_congr
        intro o
        exact positive_genus_one_edge_orbit_integral H T MI hg hn hk o F hF
      _ = _ := by rw [tsum_fintype]; simp
  rw [wpProbability, lintegral_smul_measure, hw]
  simp only [smul_eq_mul, mul_assoc]

lemma positive_genus_planar_type_nn {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hvol : 0 < volumeModel P g n) (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n)
    (L : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X : G.Moduli g n (fun _ => 0), typeSum H X k L f ∂wpProbability G g n) =
      ∫⁻ t in Icc 0 L, f t * ENNReal.ofReal (t *
        ((n.descFactorial k : ℝ) / (volumeModel P g n * (k.factorial : ℝ))) *
          oneBoundaryEnd P g (n - k) t * oneBoundaryEnd P 0 k t) := by
  have _ := hkn
  have hs : Stable g n := by unfold Stable; omega
  have hmass : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (volumeModel P g n) := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hs (fun _ => le_rfl))).symm
  let c : ℝ := (n.descFactorial k : ℝ) / (volumeModel P g n * (k.factorial : ℝ))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hcoef : (G.wpMeasure g n (fun _ => 0) univ)⁻¹ *
      (Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _ => k)) : ℝ≥0∞) =
      ENNReal.ofReal c := by
    rw [hmass, ←ENNReal.ofReal_inv_of_pos hvol, ←ENNReal.ofReal_natCast]
    change ENNReal.ofReal ((volumeModel P g n)⁻¹) *
      ENNReal.ofReal (Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _ => k)) : ℝ) = _
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hvol.le)]
    congr 1
    rw [positive_genus_one_edge_card_real T g n k hg hk]
    dsimp only [c]
    ring
  simp_rw [typeSum_eq_star H T hg]
  rw [positive_genus_one_edge_window_integral H T MI hg hn hk _
    (lengthTest_measurable L f hf), orthant_integral_scalar, hcoef,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  calc
    _ = f t * (ENNReal.ofReal c * ENNReal.ofReal
        (oneBoundaryEnd P g (n-k) t * oneBoundaryEnd P 0 k t * t)) := by ring
    _ = _ := by
      rw [←ENNReal.ofReal_mul hc]
      congr 1
      congr 1
      dsimp only [c]
      ring

/-- Complete ALL-k density. In particular k=n has its actual orbifold
component volume and MI coefficient one; no additional half is introduced. -/
theorem positive_genus_planar_nn_density {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hvol : 0 < volumeModel P g n) (L : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X : G.Moduli g n (fun _ => 0), planarSum H X L f ∂wpProbability G g n) =
      ∫⁻ t in Icc 0 L, f t * ENNReal.ofReal (t * planarCutDensity P g n t) := by
  simp_rw [planarSum_eq_sum]
  rw [lintegral_finsetSum _ (fun k _ => typeSum_measurable H T MI hg k L f hf)]
  let term (k : ℕ) (t : ℝ) : ℝ := if 2 ≤ k then
    (n.descFactorial k : ℝ) / (volumeModel P g n * (k.factorial : ℝ)) *
      oneBoundaryEnd P g (n-k) t * oneBoundaryEnd P 0 k t else 0
  have hterm (k : ℕ) : Measurable (fun t => f t * ENNReal.ofReal (t * term k t)) := by
    apply hf.mul
    apply ENNReal.measurable_ofReal.comp
    apply Continuous.measurable
    unfold term
    split_ifs
    · unfold oneBoundaryEnd boundaryVolumeModel
      fun_prop
    · simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  calc
    _ = ∑ k ∈ Finset.range (n+1), ∫⁻ t in Icc 0 L, f t * ENNReal.ofReal (t * term k t) := by
      apply Finset.sum_congr rfl
      intro k hkn
      have hkn' : k ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hkn
      by_cases hk : 2 ≤ k
      · rw [positive_genus_planar_type_nn H T MI hg hn hvol k hk hkn' L f hf]
        apply lintegral_congr
        intro t
        simp only [term, ite_eq_left hk]
        congr 1
        congr 1
        ring
      · simp only [typeSum_zero_of_unstable H _ k (Or.inl (by omega)) L f,
          term, ite_eq_right hk, mul_zero, ENNReal.ofReal_zero, lintegral_zero]
    _ = ∫⁻ t in Icc 0 L, ∑ k ∈ Finset.range (n+1), f t * ENNReal.ofReal (t * term k t) :=
      (lintegral_finsetSum _ (fun k _ => hterm k)).symm
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      change (∑ k ∈ Finset.range (n+1), f t * ENNReal.ofReal (t * term k t)) =
        f t * ENNReal.ofReal (t * planarCutDensity P g n t)
      rw [←Finset.mul_sum, ←ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        congr 1
        unfold planarCutDensity
        change (∑ k ∈ Finset.range (n+1), t * term k t) = t * (∑ k ∈ Finset.range (n+1), term k t)
        exact (Finset.mul_sum _ _ _).symm
      · intro k _
        unfold term
        split_ifs with hk
        · have hroot := oneBoundaryEnd_nonneg P G g (n-k) (by unfold Stable; omega) t ht.1
          have hcap := oneBoundaryEnd_nonneg P G 0 k (by unfold Stable; omega) t ht.1
          exact mul_nonneg ht.1 (mul_nonneg (mul_nonneg
            (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hvol.le (Nat.cast_nonneg _))) hroot) hcap)
        · simp

end WP.V5.Stage1.RegularizedHeat.CuspDenseTorus
