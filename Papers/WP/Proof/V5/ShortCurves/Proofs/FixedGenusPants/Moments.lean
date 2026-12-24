import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.TuplePartition
import Papers.WP.Proof.RandomGeometry.PantsMoments

/-! First and second factorial integrals of the original two-cusp count,
including genus zero and one. Every orbit, physical length and measure is the
original SAME T/H/G object. The finite cusp prefix is excluded only inside
this eventual calculation, so it does not alter the fixed-genus conclusion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.HTMoments
open WP.External WP.RandomGeometry WP.Critical WP.V5.Task2.ShortCurves MeasureTheory
open scoped Classical ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (RG : MulticurveRestrictionGeometry G H T) (C : CollarGeometry G H T)
  (MI : MirzakhaniIntegration G H T) {g n r : ℕ}

include MI in
theorem original_star_orbit_lintegral (hn : 2*r+3 ≤ n)
    (o : PantsStarOrbit T g n r) (L : ℝ) :
    (∫⁻ X, T.orbitSum o.val (pantsLengthTest L) X ∂G.wpMeasure g n (fun _ => 0)) =
      pantsOrthantCutIntegral P g n r (by omega) L := by
  rw [MI.orbit_integral o.val (by unfold Stable; omega)
    (by intro h; cases Prod.mk.inj h; omega)
    (by intro h; cases Prod.mk.inj h; omega)
    (pantsLengthTest L) (pantsLengthTest_measurable L),
    star_orbit_coefficient_all_genus T hn o, one_mul]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (pants_orthant_measurable r)] with x hx
  have h := ((pantsOrbitLabelIso T o).volumeProduct_eq G x hx
    (star_stable_all_genus g n r _ hn)).symm.trans
      (star_volumeProduct_all_genus P G g n r (pantsOrbitLabel T o) hn x hx)
  rw [h]

include RG C MI in
theorem original_factorial_wp_lintegral (hr : 0 < r) (hn : 2*r+3 ≤ n)
    (L : ℝ) (hL : L < 2*Real.arsinh 1) :
    (∫⁻ X : G.Moduli g n (fun _ => 0),
      ((planarCuspCount T X 2 L).descFactorial r : ℝ≥0∞) ∂G.wpMeasure g n (fun _ => 0)) =
      (Fintype.card (PantsStarOrbit T g n r) : ℝ≥0∞) *
        pantsOrthantCutIntegral P g n r (by omega) L := by
  calc
    _ = ∫⁻ X, ∑' o : PantsStarOrbit T g n r,
        T.orbitSum o.val (pantsLengthTest L) X ∂G.wpMeasure g n (fun _ => 0) := by
      exact lintegral_congr (fun X => (original_factorial_orbit_sum T RG C hr X L hL).symm)
    _ = ∑' o : PantsStarOrbit T g n r,
        ∫⁻ X, T.orbitSum o.val (pantsLengthTest L) X ∂G.wpMeasure g n (fun _ => 0) :=
      lintegral_tsum (fun o => (MI.orbitSum_measurable o.val _
        (pantsLengthTest_measurable L)).aemeasurable)
    _ = ∑' _ : PantsStarOrbit T g n r, pantsOrthantCutIntegral P g n r (by omega) L := by
      exact tsum_congr (fun o => original_star_orbit_lintegral T MI hn o L)
    _ = _ := by rw [tsum_fintype]; simp

include RG C MI in
theorem original_factorial_probability_lintegral (hr : 0 < r) (hn : 2*r+3 ≤ n)
    (L : ℝ) (hL : L < 2*Real.arsinh 1) :
    (∫⁻ X : G.Moduli g n (fun _ => 0),
      ((planarCuspCount T X 2 L).descFactorial r : ℝ≥0∞) ∂wpProbability G g n) =
      (G.wpMeasure g n (fun _ => 0) Set.univ)⁻¹ *
        (Fintype.card (PantsStarOrbit T g n r) : ℝ≥0∞) *
          pantsOrthantCutIntegral P g n r (by omega) L := by
  rw [wpProbability, lintegral_smul_measure,
    original_factorial_wp_lintegral T RG C MI hr hn L hL]
  simp only [smul_eq_mul, mul_assoc]

theorem original_star_card_real (hn : 2*r+3 ≤ n) :
    (Fintype.card (PantsStarOrbit T g n r) : ℝ) =
      (n.descFactorial (2*r) : ℝ)/(2:ℝ)^r := by
  apply (eq_div_iff (pow_ne_zero r (by norm_num : (2:ℝ) ≠ 0))).2
  exact_mod_cast star_orbit_card_all_genus T g n r hn

include RG C MI in
theorem original_factorial_moment_formula (hr : 0 < r) (hn : 2*r+3 ≤ n)
    (L : ℝ) (hL : L < 2*Real.arsinh 1) :
    (∫ X : G.Moduli g n (fun _ => 0), ((planarCuspCount T X 2 L).descFactorial r : ℝ)
      ∂wpProbability G g n) =
      ((n.descFactorial (2*r) : ℝ)/((2:ℝ)^r*volumeModel P g n))*
        weightedBoxIntegral P g (n-r) r (show r ≤ n-r by omega) L := by
  have hm : Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      ((planarCuspCount T X 2 L).descFactorial r : ℝ)) := by
    simpa only [ENNReal.toReal_natCast] using
      (original_factorial_measurable T RG C MI hr L hL).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
    (fun X => Nat.cast_nonneg ((planarCuspCount T X 2 L).descFactorial r)))
      hm.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [original_factorial_probability_lintegral T RG C MI hr hn L hL]
  have hbox := pantsBox_lintegral_eq P G g (n-r) r (show r ≤ n-r by omega)
    (by unfold Stable; omega) L
  change pantsOrthantCutIntegral P g n r (by omega) L = _ at hbox
  rw [hbox]
  have hw : 0 ≤ weightedBoxIntegral P g (n-r) r (show r ≤ n-r by omega) L :=
    integral_nonneg_of_ae (pants_box_integrand_nonneg P G g (n-r) r
      (show r ≤ n-r by omega) (by unfold Stable; omega) L)
  have hmass : (G.wpMeasure g n (fun _ => 0) Set.univ).toReal = volumeModel P g n :=
    WP.Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hw, hmass]
  rw [original_star_card_real T hn]
  ring

include RG C MI in
theorem original_first_moment_eq_cut (hn : 5 ≤ n)
    (L : ℝ) (hL : L < 2*Real.arsinh 1) :
    (∫ X : G.Moduli g n (fun _ => 0), (planarCuspCount T X 2 L : ℝ) ∂wpProbability G g n) =
      pantsFirstCutIntegral P g n L := by
  have h := original_factorial_moment_formula T RG C MI (g:=g) (r:=1) (by decide) (by omega) L hL
  simp only [Nat.descFactorial_one] at h
  rw [pantsFirstCutIntegral, dite_eq_left (show 2 ≤ n by omega)]
  convert h using 1
  simp only [Nat.mul_one, Nat.cast_mul, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.mul_one, Nat.sub_zero, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, pow_one]
  ring

include RG C MI in
theorem original_second_factorial_moment_eq_cut (hn : 7 ≤ n)
    (L : ℝ) (hL : L < 2*Real.arsinh 1) :
    (∫ X : G.Moduli g n (fun _ => 0),
      (planarCuspCount T X 2 L : ℝ)*((planarCuspCount T X 2 L : ℝ)-1) ∂wpProbability G g n) =
      pantsSecondCutIntegral P g n L := by
  have h := original_factorial_moment_formula T RG C MI (g:=g) (r:=2) (by decide) (by omega) L hL
  simp only [cast_descFactorial_two] at h
  rw [pantsSecondCutIntegral, dite_eq_left (show 4 ≤ n by omega)]
  convert h using 1
  norm_num only [Nat.reduceMul, show (4:ℕ)=3+1 by rfl, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.mul_one, Nat.sub_zero, Nat.cast_mul,
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, Nat.cast_ofNat, pow_two]
  ring

end WP.V5.Stage1.HTMoments
