import Papers.WP.Proof.RandomGeometry.V5Dense.MovingCapData
import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverCapMean

/-! Two-sided estimates of the moving band intensity and the physical single-cap integral. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace WP.V5.DenseCapCount.Mobile
open WP WP.External WP.Analysis WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.DenseGeometry.SphereVolume
open WP.V5.DenseShifts WP.V5.DenseScales WP.V5.EndpointWaists

variable (κ ℓ₀ : ℕ → ℝ)
private theorem band_card (g : ℕ) (hA : 4 ≤ κ g) :
    (movingCapBand κ g).card = ⌊κ g⌋₊+1 := by
  let K := ⌊κ g⌋₊
  have hK : 2 ≤ K := by
    have h := Nat.lt_floor_add_one (κ g)
    by_contra! hn
    have hC : (K:ℝ) < 2 := by exact_mod_cast hn
    change κ g < (K:ℝ)+1 at h
    linarith
  have h : movingCapBand κ g = Finset.Icc (K-2) (2*K-2) := by
    ext j
    simp only [movingCapBand,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    change (j < 2*K+1 ∧ K ≤ j+2 ∧ j+2 ≤ 2*K) ↔ _
    omega
  rw [h,Nat.card_Icc]
  change 2*K-2+1-(K-2)=K+1
  omega

private theorem band_weight_sum (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hk : Tendsto κ atTop atTop)
    (hw : Tendsto (fun g => denseEpsilon g (n g) * κ g) atTop (𝓝 0)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ g in atTop,
        a * (κ g) ^ (-3 / 2 : ℝ) ≤
          ∑ j ∈ movingCapBand κ g, generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g)) ∧
        (∑ j ∈ movingCapBand κ g, generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g))) ≤
          b * (κ g) ^ (-3 / 2 : ℝ) := by
  obtain ⟨a,b,ha,hb,hWeight⟩ := critical_cap_weight_power_bounds P
  let a' := (a/2)*((2:ℝ)^(-5/2:ℝ))
  let b' := b*((1/4:ℝ)^(-5/2:ℝ))
  have ha' : 0 < a' := by dsimp only [a']; positivity
  have hb' : 0 < b' := by dsimp only [b']; positivity
  refine ⟨a'/2,2*b',by positivity,by positivity,?_⟩
  filter_upwards [hk.eventually_ge_atTop 4,
    hw.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hA hEA hg hn₂
  let A := κ g
  let K := ⌊A⌋₊
  let ε := denseEpsilon g (n g)
  have hA₀ : 0 < A := by dsimp [A]; linarith
  have hKle : (K:ℝ) ≤ A := Nat.floor_le hA₀.le
  have hKadd : A < (K:ℝ)+1 := Nat.lt_floor_add_one A
  have hε := (dense_parameters_positive P g (n g) hg hn₂).2.1
  have he₁ : ε ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ A by dsimp [A]; linarith) hε.le
    change ε * A < 1/4 at hEA
    linarith
  have hTilt : primitiveSaddleX g (n g) = xCritical*(1-ε) := by
    dsimp only [ε,denseEpsilon]
    field_simp [critical_x_pos.ne']
    ring
  have hEach (j : ℕ) (hj : j ∈ movingCapBand κ g) :
      a' * A^(-5/2:ℝ) ≤ generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g)) ∧
      generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g)) ≤ b' * A^(-5/2:ℝ) := by
    obtain ⟨_,hjK,hKj⟩ := Finset.mem_filter.mp hj
    change K ≤ j+2 at hjK
    change j+2 ≤ 2*K at hKj
    have hJK : (K:ℝ) ≤ (j:ℝ)+2 := by exact_mod_cast hjK
    have hKJ : (j:ℝ)+2 ≤ 2*(K:ℝ) := by exact_mod_cast hKj
    have hLow : (1/4:ℝ)*A ≤ (j:ℝ)+1 := by dsimp [A] at *; linarith
    have hHigh : (j:ℝ)+1 ≤ 2*A := by linarith
    have hE : (j:ℝ)*ε ≤ 1/2 := by
      have hh := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ 2*A by linarith) hε.le
      change ε * A < 1/4 at hEA
      nlinarith only [hh,hEA]
    have hBern := one_add_mul_le_pow (show (-2:ℝ)≤ -ε by linarith) j
    have hLoTilt : (1/2:ℝ) ≤ (1-ε)^j := by rw [sub_eq_add_neg]; nlinarith only [hE,hBern]
    have hHiTilt : (1-ε)^j ≤ 1 := pow_le_one₀ (sub_nonneg.mpr he₁)
      (by have := hε.le; change 0 ≤ ε at this; linarith)
    have hW_eq : generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g)) =
        generalPlanarTypeWeight P (j+2) xCritical*(1-ε)^j := by
      rw [general_planar_type_weight_add_two,general_planar_type_weight_add_two,hTilt,mul_pow]
      ring
    have hPowLo := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<(j:ℝ)+1 by positivity)
      hHigh (by norm_num : (-5/2:ℝ) ≤ 0)
    have hPowHi := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<(1/4:ℝ)*A by positivity)
      hLow (by norm_num : (-5/2:ℝ) ≤ 0)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hA₀.le] at hPowLo
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤1/4) hA₀.le] at hPowHi
    obtain ⟨hW₁,hW₂⟩ := hWeight j
    have hp : 0 < ((j:ℝ)+1)^(-5/2:ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hW₀ := (mul_pos ha hp).le.trans hW₁
    rw [hW_eq]
    constructor
    · calc
        _ = (a/2)*((2:ℝ)^(-5/2:ℝ)*A^(-5/2:ℝ)) := by dsimp [a']; ring
        _ ≤ (a/2)*((j:ℝ)+1)^(-5/2:ℝ) := mul_le_mul_of_nonneg_left hPowLo (by positivity)
        _ = (a*(((j:ℝ)+1)^(-5/2:ℝ)))*(1/2) := by ring
        _ ≤ _ := mul_le_mul hW₁ hLoTilt (by norm_num) hW₀
    · calc
        _ ≤ (b*(((j:ℝ)+1)^(-5/2:ℝ)))*1 := mul_le_mul hW₂ hHiTilt
          (by positivity) (mul_nonneg hb.le hp.le)
        _ ≤ b*((1/4:ℝ)^(-5/2:ℝ)*A^(-5/2:ℝ)) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hPowHi hb.le
        _ = _ := by dsimp [b']; ring
  have hCard : ((movingCapBand κ g).card:ℝ) = (K:ℝ)+1 := by
    rw [band_card κ g hA,Nat.cast_add,Nat.cast_one]
  have hA₄ : 4 ≤ A := hA
  have hScale : A*A^(-5/2:ℝ) = A^(-3/2:ℝ) := by
    calc
      _ = A^((1:ℝ)+(-5/2)) := by rw [Real.rpow_add hA₀,Real.rpow_one]
      _ = _ := by norm_num
  constructor
  · calc
      _ = (A/2)*(a'*A^(-5/2:ℝ)) := by rw [←hScale]; ring
      _ ≤ ((movingCapBand κ g).card:ℝ)*(a'*A^(-5/2:ℝ)) :=
        mul_le_mul_of_nonneg_right (by rw [hCard]; linarith) (by positivity)
      _ = ∑ _j ∈ movingCapBand κ g, a'*A^(-5/2:ℝ) := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => (hEach j hj).1
  · calc
      _ ≤ ∑ _j ∈ movingCapBand κ g, b'*A^(-5/2:ℝ) :=
        Finset.sum_le_sum fun j hj => (hEach j hj).2
      _ = ((movingCapBand κ g).card:ℝ)*(b'*A^(-5/2:ℝ)) := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (2*A)*(b'*A^(-5/2:ℝ)) :=
        mul_le_mul_of_nonneg_right (by rw [hCard]; linarith) (by positivity)
      _ = _ := by rw [←hScale]; ring

/-- The finite intensity in the relative first and second moment formulas. -/
def intensity (P : PsiTheory) (g n : ℕ) : ℝ :=
  ∑ j ∈ movingCapBand κ g, denseQ g n*(ℓ₀ g) ^ 2*
    generalPlanarTypeWeight P (j+2) (primitiveSaddleX g n)

theorem intensity_bounds (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hk : Tendsto κ atTop atTop)
    (hw : Tendsto (fun g => denseEpsilon g (n g) * κ g) atTop (𝓝 0)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ g in atTop,
      a * (denseQ g (n g) * (ℓ₀ g) ^ 2 * (κ g) ^ (-3 / 2 : ℝ)) ≤ intensity κ ℓ₀ P g (n g) ∧
      intensity κ ℓ₀ P g (n g) ≤ b * (denseQ g (n g) * (ℓ₀ g) ^ 2 * (κ g) ^ (-3 / 2 : ℝ)) := by
  obtain ⟨a,b,ha,hb,hbnd⟩ := band_weight_sum κ P n hn hk hw
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [hbnd,eventually_ge_atTop (1:ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g h hg hng
  have hq := (dense_parameters_positive P g (n g) hg hng).2.2.1
  have hs : 0 ≤ denseQ g (n g) * (ℓ₀ g) ^ 2 := by positivity
  unfold intensity
  rw [← Finset.mul_sum]
  constructor
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h.1 hs)
  · exact (mul_le_mul_of_nonneg_left h.2 hs).trans_eq (by ring)

theorem intensity_top (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hk : Tendsto κ atTop atTop)
    (hw : Tendsto (fun g => denseEpsilon g (n g) * κ g) atTop (𝓝 0))
    (hmass : Tendsto (fun g =>
      denseQ g (n g) * (ℓ₀ g) ^ 2 * (κ g) ^ (-3 / 2 : ℝ)) atTop atTop) :
    Tendsto (fun g => intensity κ ℓ₀ P g (n g)) atTop atTop := by
  obtain ⟨a,b,ha,_,h⟩ := intensity_bounds κ ℓ₀ P n hn hk hw
  exact tendsto_atTop_mono' _ (h.mono fun _ hg => hg.1)
    ((tendsto_const_nhds (x := a)).pos_mul_atTop ha hmass)

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G) (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T)

/-- The literal number of eligible planar caps in the moving band. -/
def capCount {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : ℕ :=
  ∑ j ∈ movingCapBand κ g, H.planarCount X (j+2) (ℓ₀ g)

include T MI in
/-- The exact one-cap ratio formula for the actual count in the moving band. -/
theorem moving_cap_count_mean_relative (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hk : Tendsto κ atTop atTop) (hl : Tendsto ℓ₀ atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < ℓ₀ g)
    (hw : Tendsto (fun g => denseEpsilon g (n g) * κ g) atTop (𝓝 0))
    (e : ℝ) (he : 0 < e) (he₁ : e ≤ 1) :
    ∀ᶠ g in atTop,
      let μ := ∫ X : G.Moduli g (n g) (fun _ => 0), (capCount κ ℓ₀ H X : ℝ)
        ∂wpProbability G g (n g)
      (1-e)*intensity κ ℓ₀ P g (n g) ≤ μ ∧
        μ ≤ (1+e)^2*intensity κ ℓ₀ P g (n g) := by
  have hExp : Tendsto (fun g => Real.exp (ℓ₀ g)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hl
  filter_upwards [hp,hk.eventually_ge_atTop 4,
    hw.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    dense_window_data n hn 1,dense_shifts_uniform P n hn 1 e he,
    eventually_ge_atTop (2:ℕ),hExp.eventually_lt_const (show 1<1+e by linarith)]
    with g hLg hA hEA hWindow hShifts hg hExpG
  obtain ⟨hg₁,hng,hε,_,hWindow⟩ := hWindow
  let L := ℓ₀ g
  have hL₀ : 0 ≤ L := hLg.le
  obtain ⟨hx,_,hQ,hM,hS⟩ := dense_parameters_positive P g (n g) hg₁ hng
  let A := κ g
  let K := ⌊A⌋₊
  have hKle : (K:ℝ) ≤ A := Nat.floor_le (by dsimp [A]; linarith)
  have hSsq : denseS P g (n g)^2 =
      denseQ g (n g)*areaMoment P 2 (primitiveSaddleX g (n g)) :=
    Real.sq_sqrt (mul_pos hQ hM).le
  let w := fun j : ℕ => denseQ g (n g)*L^2*
    generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g))
  let m := fun j : ℕ => ∫ X : G.Moduli g (n g) (fun _ => 0),
    (H.planarCount X (j+2) L : ℝ) ∂wpProbability G g (n g)
  have hEach (j : ℕ) (hj : j ∈ movingCapBand κ g) :
      (1-e)*w j ≤ m j ∧ m j ≤ (1+e)^2*w j := by
    have hJ : j+2 ≤ 2*K := (Finset.mem_filter.mp hj).2.2
    have hJ' : (j:ℝ)+2 ≤ 2*A := (show (j:ℝ)+2 ≤ 2*(K:ℝ) by exact_mod_cast hJ).trans (by linarith)
    have hBound : (j:ℝ)+2 ≤ 1/denseEpsilon g (n g) := by
      apply (le_div_iff₀ hε).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hJ' hε.le,hEA]
    have hjN : j+2 ≤ n g :=
      (hWindow (j+2) (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hBound)).trans
        (Nat.sub_le _ _)
    have hSh := hShifts (j+1) (by push_cast; linarith)
    have hW : 0 ≤ w j := by
      change 0 ≤ denseQ g (n g)*L^2*generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g))
      apply mul_nonneg (mul_nonneg hQ.le (sq_nonneg _))
      exact general_planar_type_weight_nonneg P _ _ hx.1.le
    let t := L*denseS P g (n g)/((j:ℝ)+1)
    have ht : 0 ≤ t := div_nonneg (mul_nonneg hL₀ hS.le) (by positivity)
    have h1 : 0 < (j:ℝ)+1 := by positivity
    have hRadius : capScoreRadius P g (n g) (j+2) t = L := by
      dsimp only [capScoreRadius,t]
      push_cast
      field_simp [h1.ne',hS.ne']
      ring
    have hNorm : t^2 * denseCapMarkWeight P (primitiveSaddleX g (n g)) j = w j := by
      simp only [t,w,div_pow,mul_pow,hSsq,denseCapMarkWeight]
      field_simp [h1.ne',hM.ne']
    have hMean := original_cap_one_mean_between H T MI g (n g) j hg hjN t ht
    dsimp only at hMean
    rw [hRadius,hNorm] at hMean
    change shiftedRatio P g (n g) (j+1) * w j ≤ m j ∧
      m j ≤ Real.exp L * (shiftedRatio P g (n g) (j+1) * w j) at hMean
    obtain ⟨hShL,hShR⟩ := abs_le.mp hSh
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith) hW).trans hMean.1
    · refine hMean.2.trans (show _ ≤ (1+e)*((1+e)*w j) from ?_) |>.trans_eq (by ring)
      exact mul_le_mul hExpG.le (mul_le_mul_of_nonneg_right (by linarith) hW)
        (mul_nonneg (by linarith) hW) (by linarith)
  dsimp only
  have hsum : (∫ X : G.Moduli g (n g) (fun _ => 0), (capCount κ ℓ₀ H X : ℝ)
      ∂wpProbability G g (n g)) = ∑ j ∈ movingCapBand κ g, m j := by
    simp_rw [capCount,Nat.cast_sum]
    exact integral_finsetSum _ (fun j _ =>
      WP.V5.Stage1.SinglePlanar.single_planar_integrable G T MI hg (j+2) L)
  rw [hsum]
  change (1-e)*(∑ j ∈ movingCapBand κ g, w j) ≤ _ ∧
    _ ≤ (1+e)^2*(∑ j ∈ movingCapBand κ g, w j)
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun j hj => (hEach j hj).1),
    Finset.sum_le_sum (fun j hj => (hEach j hj).2)⟩

include T MI in
theorem moving_cap_count_mean_tendsto_atTop (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hk : Tendsto κ atTop atTop) (hl : Tendsto ℓ₀ atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < ℓ₀ g)
    (hw : Tendsto (fun g => denseEpsilon g (n g) * κ g) atTop (𝓝 0))
    (hmass : Tendsto (fun g =>
      denseQ g (n g) * (ℓ₀ g) ^ 2 * (κ g) ^ (-3 / 2 : ℝ)) atTop atTop) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0), (capCount κ ℓ₀ H X : ℝ)
      ∂wpProbability G g (n g)) atTop atTop := by
  have ht := intensity_top κ ℓ₀ P n hn hk hw hmass
  have hlim := (tendsto_const_nhds (x := (1-1/2:ℝ))).pos_mul_atTop (by norm_num) ht
  apply tendsto_atTop_mono' _ _ hlim
  exact (moving_cap_count_mean_relative κ ℓ₀ H T MI n hn hk hl hp hw
    (1/2) (by norm_num) (by norm_num)).mono fun _ h => h.1

include T MI in
theorem moving_cap_count_mean_mul_length (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hk : Tendsto κ atTop atTop) (hl : Tendsto ℓ₀ atTop (𝓝 0))
    (hp : ∀ᶠ g in atTop, 0 < ℓ₀ g)
    (hw : Tendsto (fun g => denseEpsilon g (n g) * κ g) atTop (𝓝 0))
    (hnest : Tendsto (fun g =>
      denseQ g (n g) * (ℓ₀ g) ^ 2 * (κ g) ^ (-3 / 2 : ℝ) * (ℓ₀ g) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun g => (∫ X : G.Moduli g (n g) (fun _ => 0), (capCount κ ℓ₀ H X : ℝ)
      ∂wpProbability G g (n g)) * (ℓ₀ g) ^ 2) atTop (𝓝 0) := by
  obtain ⟨a,b,_,hb,hbnd⟩ := intensity_bounds κ ℓ₀ P n hn hk hw
  have hlim := hnest.const_mul ((1+1)^2*b)
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun g => mul_nonneg
      (integral_nonneg (fun _ => Nat.cast_nonneg _)) (sq_nonneg _)
  filter_upwards [hbnd,moving_cap_count_mean_relative κ ℓ₀ H T MI n hn hk hl hp hw
    1 zero_lt_one le_rfl] with g hg hd
  apply (mul_le_mul_of_nonneg_right (hd.2.trans
    (mul_le_mul_of_nonneg_left hg.2 (sq_nonneg _))) (sq_nonneg (ℓ₀ g))).trans_eq
  ring

end WP.V5.DenseCapCount.Mobile
