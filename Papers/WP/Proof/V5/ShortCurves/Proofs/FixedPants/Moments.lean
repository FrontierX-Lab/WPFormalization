import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedPants.ProfileShift

/-! Actual fixed physical-window factorial moments, from the original WP
pants orbit integral. All boundary-length and label normalizations are kept. -/

noncomputable section
universe u v w z
namespace WP.V5.Stage1.FixedPants
open Set Filter MeasureTheory Task2.ShortCurves RandomGeometry WP.External
open scoped Topology BigOperators

lemma profile_box_ratio_tendsto (P : PsiTheory) (r : ℕ) (hr : 1 ≤ r)
    (m : ℕ → ℕ) (hm : ∀ g, r ≤ m g) (L : ℝ) (hL : 0 < L) :
    Tendsto (fun g : ℕ => weightedBoxIntegral P g (m g) r (hm g) L /
      (volumeModel P g (m g)*(pantsBoundaryMass (densityY ((m g : ℝ)/g)) L/2)^r))
      atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨G,hG⟩ := weightedBoxIntegral_profile_uniform P r hr L hL (ε/2) (half_pos hε)
  refine ⟨G,?_⟩
  intro g hg
  rw [Real.dist_eq]
  exact (hG g hg (m g) (hm g)).trans_lt (half_lt_self hε)

lemma fixed_pants_moment_normalization (P : PsiTheory) (g n r : ℕ)
    (hg : 2 ≤ g) (hr : 1 ≤ r) (hn : 2*r ≤ n) (L : ℝ) (hL : 0 < L) :
    (((n.descFactorial (2*r) : ℝ)/((2 : ℝ)^r*volumeModel P g n))*
      weightedBoxIntegral P g (n-r) r (show r ≤ n-r by omega) L) /
        (pantsScale g n*pantsBoundaryMass (densityY ((n : ℝ)/g)) L)^r =
    (pantsFixedOrderBase P g n r 1/(pantsScale g n)^r) *
      (weightedBoxIntegral P g (n-r) r (show r ≤ n-r by omega) L /
        (volumeModel P g (n-r)*(pantsBoundaryMass (densityY (((n-r : ℕ) : ℝ)/g)) L/2)^r)) *
      (pantsBoundaryMass (densityY (((n-r : ℕ) : ℝ)/g)) L /
        pantsBoundaryMass (densityY ((n : ℝ)/g)) L)^r := by
  have hY (m : ℕ) : densityY ((m : ℝ)/g) ∈ Icc (0 : ℝ) y₀ := by
    have hy := (Analysis.densityY_spec ((m : ℝ)/g) (by positivity)).1
    exact ⟨hy.1,hy.2.le⟩
  have hV := (diagonal_volume_pos_nonempty P g n (by omega)
    (by unfold Stable; omega)).ne'
  have hV' := (diagonal_volume_pos_nonempty P g (n-r) (by omega)
    (by unfold Stable; omega)).ne'
  have hB := (pantsBoundaryMass_pos _ L (hY n) hL).ne'
  have hB' := (pantsBoundaryMass_pos _ L (hY (n-r)) hL).ne'
  have hq : pantsScale g n ≠ 0 := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hgR : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    exact (div_pos (mul_pos (by linarith) (by linarith))
      (show 0 < 8*(g : ℝ)*profileC ((n : ℝ)/g) from
        mul_pos (by positivity) (Analysis.volume_profile_C_pos _ (by positivity)))).ne'
  unfold pantsFixedOrderBase
  simp only [one_pow, mul_pow, div_pow]
  field_simp

/-- Every positive fixed factorial order of the actual pants count has the
original fixed-length boundary profile, without any limit assumption on n/g. -/
theorem fixed_physical_pants_factorial_moments
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (r : ℕ) (hr : 1 ≤ r) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (L : ℝ) (hL : 0 < L) (hcollar : L < 2*Real.arsinh 1) :
    Tendsto (fun g : ℕ =>
      (∫ X : G.Moduli g (n g) (fun _ => 0), ((H.pantsCount X L).descFactorial r : ℝ)
        ∂(wpProbability G g (n g))) /
          (pantsScale g (n g)*pantsBoundaryMass (densityY ((n g : ℝ)/g)) L)^r)
      atTop (𝓝 1) := by
  let m : ℕ → ℕ := fun g => max r (n g-r)
  have hm : ∀ g, r ≤ m g := fun _ => le_max_left _ _
  have hbox := profile_box_ratio_tendsto P r hr m hm L hL
  have hbase := pants_fixed_order_base_asymptotic P r n (fun _ => 1) hn
    (Eventually.of_forall (fun _ => one_ne_zero))
  simp only [one_pow, mul_one] at hbase
  have hshift := (pantsBoundaryMass_fixed_shift_ratio r n (hn.eventually_ge_atTop r) L hL).pow r
  have ht := (hbase.mul hbox).mul hshift
  simp only [one_mul, one_pow] at ht
  apply ht.congr'
  filter_upwards [hn.eventually_ge_atTop (2*r),eventually_ge_atTop (2 : ℕ)] with g hng hg
  have hmax : m g = n g-r := max_eq_right (by omega)
  rw [pants_factorial_moment_formula G H T C MI hg (by omega) hng L hcollar]
  simpa only [hmax] using (fixed_pants_moment_normalization P g (n g) r hg hr hng L hL).symm

end WP.V5.Stage1.FixedPants
