import Papers.WP.Proof.RandomGeometry.V5Dense.MovingCapPairs
import Papers.WP.Proof.RandomGeometry.V5Dense.MovingCapDisjoint
import Papers.WP.Proof.RandomGeometry.PantsProbability
import Papers.WP.Proof.Spectral.VanishingGap

/-! Concentration of the actual count of planar caps at a moving physical scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
universe u v w z

namespace WP.V5.DenseCapCount.Mobile
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts

variable (κ ℓ₀ : ℕ → ℝ)
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

theorem moving_cap_count_measurable :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => (capCount κ ℓ₀ H X : ℝ)) := by
  simp only [capCount,Nat.cast_sum]
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (H.measurable_planarCount g n (j+2) (ℓ₀ g))

theorem moving_cap_count_memLp (C : CollarGeometry G H T)
    (hL : ℓ₀ g < 2 * Real.arsinh 1) (p : ℝ≥0∞) :
    MemLp (fun X : G.Moduli g n (fun _ => 0) => (capCount κ ℓ₀ H X : ℝ)) p
      (wpProbability G g n) := by
  let := wpProbability_isFinite G g n
  apply MemLp.of_bound (moving_cap_count_measurable κ ℓ₀ (H := H)).aestronglyMeasurable
    (((3*g+n-3 : ℕ) : ℝ))
  filter_upwards [] with X
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  apply Nat.cast_le.mpr
  classical
  rw [← moving_caps_card κ ℓ₀ (H := H)]
  calc
    _ ≤ (H.shortPrimitive X (ℓ₀ g)).card := by
      apply Finset.card_le_card
      intro γ hγ
      obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp hγ
      exact (H.mem_shortPrimitive X _ _).mpr ((H.mem_shortPlanar X (j+2) _ _).mp h).1
    _ ≤ 3*g+n-3 := by
      rw [← H.primitiveCount_eq_card]
      exact short_primitive_count_le T C (ℓ₀ g) hL X

private theorem nat_factorial_cast_real (k : ℕ) :
    ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  by_cases h : k = 0
  · subst k
    norm_num
  · rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤k),Nat.cast_one]

include MI in
/-- Exact expected second factorial count in the moving band. No independence of the
two cap sizes or locations is used. The ordinary integral and the two
nonnegative integrals all refer to the same actual WP probability law. -/
theorem moving_factorial_integral_eq (C : CollarGeometry G H T)
    (hg : 1 ≤ g) (hL : ℓ₀ g < 2 * Real.arsinh 1) :
    (∫ X : G.Moduli g n (fun _ => 0),
      (capCount κ ℓ₀ H X : ℝ) * ((capCount κ ℓ₀ H X : ℝ) - 1)
        ∂wpProbability G g n) =
    movingDisjointOrbitMean κ ℓ₀ T g n +
      2 * (∫⁻ X : G.Moduli g n (fun _ => 0), ((movingNestedPairs κ ℓ₀ (H := H) X).card : ℝ≥0∞)
        ∂wpProbability G g n).toReal := by
  classical
  let M := G.Moduli g n (fun _ => 0)
  let μ := wpProbability G g n
  let := wpProbability_isFinite G g n
  let J := Fin 2 → ↥(movingCapBand κ g)
  let k (j : J) (i : Fin 2) := (j i).val + 2
  let I : Fin 2 → Set ℝ := fun _ => Ioc 0 (ℓ₀ g)
  let D (j : J) (X : M) := generalPlanarStarWindowSum T g n 2 (k j) (pantsWindowTest I) X
  let d (X : M) := (∑ j : J, D j X).toReal
  let Z (X : M) := (capCount κ ℓ₀ H X : ℝ)
  let N (X : M) := ((movingNestedPairs κ ℓ₀ (H := H) X).card : ℝ)
  have hI (i) : MeasurableSet (I i) := measurableSet_Ioc
  have hsub (i) : I i ⊆ Icc 0 (ℓ₀ g) := Ioc_subset_Icc_self
  have hDFinite (j : J) (X : M) : D j X ≠ ⊤ := by
    apply ne_top_of_le_ne_top (by simp : (generalPlanarWindowCount H X (k j)
      (ℓ₀ g) I : ℝ≥0∞) ≠ ⊤)
    exact generalPlanar_star_le_count H T C hg X (k j) _ hL I hsub
  have hdReal (X : M) : d X = ∑ j : J, (D j X).toReal := by
    exact ENNReal.toReal_sum (fun j _ => hDFinite j X)
  have hDInt (j : J) : Integrable (fun X => (D j X).toReal) μ :=
    memLp_one_iff_integrable.mp (generalPlanarStarWindowSum_memLp H T C MI hg (k j)
      _ hL I hI hsub μ 1)
  have hdInt : Integrable d μ := by
    rw [funext hdReal]
    exact integrable_finsetSum _ (fun j _ => hDInt j)
  have hZ := moving_cap_count_memLp κ ℓ₀ T C hL (g:=g) (n:=n) 2
  have hZInt : Integrable Z μ := hZ.integrable (by norm_num)
  have hF : Integrable (fun X => Z X * (Z X - 1)) μ := by
    convert hZ.integrable_sq.sub hZInt using 1
    funext X
    simp only [Pi.sub_apply]
    ring
  have hPointwise (X : M) : Z X * (Z X - 1) = d X + 2 * N X := by
    have h := moving_factorial_eq_star_add_nested κ ℓ₀ T C hg X hL
    change ((capCount κ ℓ₀ H X * (capCount κ ℓ₀ H X - 1) : ℕ) : ℝ≥0∞) =
      (∑ j : J, D j X) + 2 * ((movingNestedPairs κ ℓ₀ (H := H) X).card : ℝ≥0∞) at h
    have hb : (∑ j : J, D j X) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j _ => hDFinite j X)
    have hc := congrArg ENNReal.toReal h
    have hTwo : (2:ℝ≥0∞) * ((movingNestedPairs κ ℓ₀ (H := H) X).card:ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (by simp)
    rw [ENNReal.toReal_add hb hTwo, ENNReal.toReal_mul] at hc
    simpa only [ENNReal.toReal_natCast, ENNReal.toReal_ofNat, nat_factorial_cast_real] using hc
  have hNReal (X : M) : N X = (Z X * (Z X - 1) - d X) / 2 := by
    linarith only [hPointwise X]
  have hNInt : Integrable N μ := by
    rw [funext hNReal]
    exact (hF.sub hdInt).div_const _
  have hDIntegral : (∫ X, d X ∂μ) = movingDisjointOrbitMean κ ℓ₀ T g n := by
    simp_rw [hdReal]
    rw [integral_finsetSum _ (fun j _ => hDInt j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun _ => ENNReal.toReal_nonneg))
      (hDInt j).aestronglyMeasurable]
    exact congrArg ENNReal.toReal (lintegral_congr (fun X => ENNReal.ofReal_toReal (hDFinite j X)))
  have hNIntegral : (∫ X, N X ∂μ) =
      (∫⁻ X : M, ((movingNestedPairs κ ℓ₀ (H := H) X).card : ℝ≥0∞) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun X => show 0 ≤ N X from Nat.cast_nonneg _))
      hNInt.aestronglyMeasurable]
    simp [N]
  change (∫ X, Z X * (Z X - 1) ∂μ) = _
  simp_rw [hPointwise]
  rw [integral_add hdInt (hNInt.const_mul _),integral_const_mul,hDIntegral,hNIntegral]

include MI in
theorem moving_factorial_integral_normalized (C : CollarGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hk : Tendsto κ atTop atTop) (hl : Tendsto ℓ₀ atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < ℓ₀ g)
    (hw : Tendsto (fun g => denseEpsilon g (n g) * κ g) atTop (𝓝 0))
    (hmass : Tendsto (fun g =>
      denseQ g (n g) * (ℓ₀ g) ^ 2 * (κ g) ^ (-3 / 2 : ℝ)) atTop atTop) :
    Tendsto (fun g =>
      (∫ X : G.Moduli g (n g) (fun _ => 0),
        (capCount κ ℓ₀ H X : ℝ) * ((capCount κ ℓ₀ H X : ℝ) - 1)
          ∂wpProbability G g (n g)) /
      (∫ X : G.Moduli g (n g) (fun _ => 0), (capCount κ ℓ₀ H X : ℝ)
        ∂wpProbability G g (n g))^2) atTop (𝓝 1) := by
  let m g := ∫ X : G.Moduli g (n g) (fun _ => 0), (capCount κ ℓ₀ H X : ℝ)
    ∂wpProbability G g (n g)
  let N g := (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
    ((movingNestedPairs κ ℓ₀ (H := H) X).card:ℝ≥0∞) ∂wpProbability G g (n g)).toReal
  have hm : Tendsto m atTop atTop :=
    moving_cap_count_mean_tendsto_atTop κ ℓ₀ H T MI n hn hk hl hp hw hmass
  have hD := moving_disjoint_orbit_mean_normalized κ ℓ₀ T MI n hn hk hl hp hw hmass
  have hN : Tendsto (fun g => N g / m g) atTop (𝓝 0) :=
    moving_nested_pairs_mean_normalized_zero κ ℓ₀ T MI C n hn hk hl hp hw hmass
  have hNN : Tendsto (fun g => 2 * (N g / m g) * (m g)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (hN.const_mul 2).mul (tendsto_inv_atTop_zero.comp hm)
  have ht := hD.add hNN
  rw [add_zero] at ht
  apply ht.congr'
  have hδ : 0 < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  filter_upwards [eventually_ge_atTop (1:ℕ), hl.eventually_lt_const hδ]
    with g hg hL
  rw [moving_factorial_integral_eq κ ℓ₀ T MI C hg hL]
  change movingDisjointOrbitMean κ ℓ₀ T g (n g)/m g^2 + 2*(N g / m g)*(m g)⁻¹ =
    (movingDisjointOrbitMean κ ℓ₀ T g (n g)+2*N g)/m g^2
  simp only [pow_two,div_eq_mul_inv,mul_inv_rev]
  ring

include MI in
/-- The moving cap count divided by its own expectation
converges to one in probability on the actual WP sequence. -/
theorem moving_cap_count_concentration (C : CollarGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hk : Tendsto κ atTop atTop) (hl : Tendsto ℓ₀ atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < ℓ₀ g)
    (hw : Tendsto (fun g => denseEpsilon g (n g) * κ g) atTop (𝓝 0))
    (hmass : Tendsto (fun g =>
      denseQ g (n g) * (ℓ₀ g) ^ 2 * (κ g) ^ (-3 / 2 : ℝ)) atTop atTop) :
    let m g := ∫ X : G.Moduli g (n g) (fun _ => 0), (capCount κ ℓ₀ H X : ℝ)
      ∂wpProbability G g (n g)
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun g => (wpProbability G g (n g)).real
        {X | ε ≤ |(capCount κ ℓ₀ H X : ℝ) / m g - 1|}) atTop (𝓝 0) := by
  intro m
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hδ : 0 < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  have hX : ∀ᶠ g in atTop,
      MemLp (fun X => (capCount κ ℓ₀ H X : ℝ)) 2 (wpProbability G g (n g)) := by
    filter_upwards [hl.eventually_lt_const hδ] with g hL
    exact moving_cap_count_memLp κ ℓ₀ T C hL 2
  have hm : Tendsto m atTop atTop :=
    moving_cap_count_mean_tendsto_atTop κ ℓ₀ H T MI n hn hk hl hp hw hmass
  have hMean : Tendsto (fun g => m g / m g) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hm.eventually_gt_atTop 0] with g hg
    exact (div_self hg.ne').symm
  exact first_second_factorial_concentration_of_eventually (fun g => wpProbability G g (n g))
    hprob (fun g X => (capCount κ ℓ₀ H X : ℝ)) hX m hm hMean
    (moving_factorial_integral_normalized κ ℓ₀ T MI C n hn hk hl hp hw hmass)

end WP.V5.DenseCapCount.Mobile
