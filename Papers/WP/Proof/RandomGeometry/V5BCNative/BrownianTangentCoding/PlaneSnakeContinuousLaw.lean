import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeGaussianIncrements
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeContinuousLaw

/-! The real-time plane path law comes from the original two-sided
Gaussian coordinate law. Continuous versions on the two halves use the
compact lifetime estimates, and agree at the zero lifetime root. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace WP.V5.Brownian.TangentCoding

private theorem plane_half_covariance (X : C(ℝ, ℝ)) {side : ℝ}
    (hSide : side = 1 ∨ side = -1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    finiteLifetimeCovariance (fun u => X (side * u)) s t =
      planeLifetimeCovariance X (side * s) (side * t) := by
  have hNeg (a b : ℝ) (hab : a ≤ b) : (fun u : ℝ => -u) '' Icc a b = Icc (-b) (-a) := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨neg_le_neg hv.2, neg_le_neg hv.1⟩
    · intro hu
      exact ⟨-u, ⟨by linarith only [hu.2], by linarith only [hu.1]⟩, neg_neg u⟩
  rcases hSide with rfl | rfl
  · simp only [one_mul]
    rw [planeLifetimeCovariance, planeLifetimeInterval, ite_eq_left (mul_nonneg hs ht)]
    rfl
  · simp only [neg_mul, one_mul]
    rw [planeLifetimeCovariance, planeLifetimeInterval,
      ite_eq_left (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs) (neg_nonpos.mpr ht))]
    change sInf ((X ∘ fun u : ℝ => -u) '' uIcc s t) = sInf (X '' uIcc (-s) (-t))
    have hImage : X '' ((fun u : ℝ => -u) '' uIcc s t) =
        (X ∘ fun u : ℝ => -u) '' uIcc s t := image_image _ _ _
    rw [← hImage]
    rcases le_total s t with h | h
    · rw [uIcc_of_le h, uIcc_of_ge (neg_le_neg h), hNeg s t h]
    · rw [uIcc_of_ge h, uIcc_of_le (neg_le_neg h), hNeg t s h]

private theorem plane_half_kolmogorov (X : C(ℝ, ℝ)) (hX : ∀ t, 0 ≤ X t) (h0 : X 0 = 0)
    {side : ℝ} (hSide : side = 1 ∨ side = -1) {N : ℝ} (hN : 0 ≤ N) {K : ℝ≥0}
    (hHolder : HolderOnWith K (1 / 8) X (Icc (-N) N)) :
    IsAEKolmogorovProcess (fun (s : ℝ≥0) (ω : ℝ → ℝ) => ω (side * projIcc 0 N hN s))
      (planeSnakeGaussianCoordinateLaw X hX h0).toMeasure 32 2
      ((Nat.doubleFactorial 31 : ℝ≥0) * (2 * K) ^ 16) := by
  let e : C(ℝ, ℝ) := ⟨fun u => X (side * u), X.continuous.comp (by fun_prop)⟩
  have hIso : Isometry (fun u : ℝ => side * u) := by
    apply Isometry.of_dist_eq
    intro s t
    rw [Real.dist_eq, ← mul_sub, abs_mul, Real.dist_eq]
    rcases hSide with rfl | rfl <;> simp
  have hSideMem (s : ℝ) (hs : s ∈ Icc 0 N) : side * s ∈ Icc (-N) N := by
    rcases hs with ⟨hs₀, hsN⟩
    rcases hSide with rfl | rfl <;> norm_num <;> constructor <;> linarith only [hs₀, hsN, hN]
  have hE : HolderOnWith K (1 / 8) e (Icc 0 N) := by
    intro s hs t ht
    have h := hHolder _ (hSideMem s hs) _ (hSideMem t ht)
    rwa [hIso.edist_eq] at h
  apply IsKolmogorovProcess.IsAEKolmogorovProcess
  refine ⟨fun s t => ?_, fun s t => ?_, by norm_num, by norm_num⟩
  · rw [← BorelSpace.measurable_eq]
    exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  let a := projIcc 0 N hN (s : ℝ)
  let b := projIcc 0 N hN (t : ℝ)
  let v := (X (side * a) + X (side * b) - 2 * planeLifetimeCovariance X (side * a) (side * b)).toNNReal
  simp only [ENNReal.rpow_ofNat, edist_dist, Real.dist_eq]
  change (∫⁻ ω, (fun x : ℝ => ENNReal.ofReal |x| ^ 32) (ω (side * a) - ω (side * b))
      ∂(planeSnakeGaussianCoordinateLaw X hX h0).toMeasure) ≤ _
  rw [(hasLaw_sub_planeSnakeGaussianCoordinateLaw X hX h0 (side * a) (side * b)).lintegral_comp
    (f := fun x : ℝ => ENNReal.ofReal |x| ^ 32) (by fun_prop), gaussian_moment32]
  have hTime : edist a b ≤ edist s t := by
    simpa only [a, b, ENNReal.coe_one, one_mul, NNReal.isometry_coe.edist_eq] using
      (LipschitzWith.projIcc hN).edist_le_mul (s : ℝ) (t : ℝ)
  have hV : (v : ℝ≥0∞) ≤ (2 * K : ℝ≥0) * edist s t ^ (1 / 8 : ℝ) := by
    have h := variance_le_holder_lifetime hE a b
    change ((X (side * a) + X (side * b) -
      2 * finiteLifetimeCovariance (fun u => X (side * u)) a b).toNNReal : ℝ≥0∞) ≤ _ at h
    rw [plane_half_covariance X hSide a.property.1 b.property.1] at h
    exact h.trans (by gcongr)
  calc
    _ ≤ (Nat.doubleFactorial 31 : ℝ≥0∞) *
        ((2 * K : ℝ≥0) * edist s t ^ (1 / 8 : ℝ)) ^ 16 := by gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_ofNat (edist s t ^ (1 / 8 : ℝ)), ← ENNReal.rpow_mul,
        show (1 / 8 : ℝ) * 16 = 2 by norm_num, ENNReal.rpow_ofNat, edist_dist]
      push_cast
      ring

private theorem exists_continuous_plane_half (X : C(ℝ, ℝ)) (hX : ∀ t, 0 ≤ X t) (h0 : X 0 = 0)
    (hHolder : ∀ n : ℕ, ∃ K : ℝ≥0, HolderOnWith K (1 / 8) X (Icc (-((n : ℝ) + 1)) (n + 1)))
    {side : ℝ} (hSide : side = 1 ∨ side = -1) :
    ∃ Y : ℝ≥0 → (ℝ → ℝ) → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      ∀ t, Y t =ᵐ[(planeSnakeGaussianCoordinateLaw X hX h0).toMeasure] fun ω => ω (side * t) := by
  classical
  let μ := (planeSnakeGaussianCoordinateLaw X hX h0).toMeasure
  let U (n : ℕ) : Set ℝ≥0 := Ico 0 (n + 1)
  let cover := isCoverWithBoundedCoveringNumber_Ico_nnreal
  have hLocal (n : ℕ) : ∃ Y : ℝ≥0 → (ℝ → ℝ) → ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ ω, ContinuousOn (Y · ω) (U n)) ∧ ∀ t ∈ U n, Y t =ᵐ[μ] fun ω => ω (side * t) := by
    obtain ⟨K, hK⟩ := hHolder n
    have hN : (0 : ℝ) ≤ n + 1 := by positivity
    obtain ⟨Y, hMeas, hMod, hH⟩ := exists_modification_holder_aux (cover.hasBoundedCoveringNumber n)
      (cover.isOpen n) (plane_half_kolmogorov X hX h0 hSide hN hK) (cover.c_ne_top n) zero_lt_one
      (by norm_num) (hβ_pos := show (0 : ℝ≥0) < 1 / 64 by norm_num) (by norm_num)
    refine ⟨Y, hMeas, fun ω => (hH ω).choose_spec.continuousOn (by norm_num), fun t ht => ?_⟩
    have htN : (t : ℝ) ∈ Icc 0 ((n : ℝ) + 1) := ⟨t.property, by exact_mod_cast ht.2.le⟩
    simpa only [projIcc_of_mem hN htN] using hMod t ht
  choose Y hMeas hCont hMod using hLocal
  have hSub (n m : ℕ) : U (min n m) ⊆ U n ∧ U (min n m) ⊆ U m :=
    ⟨cover.mono _ _ (min_le_left _ _), cover.mono _ _ (min_le_right _ _)⟩
  let G : Set (ℝ → ℝ) := ⋂ n : ℕ, ⋂ m : ℕ, {ω | ∀ t ∈ U (min n m), Y n t ω = Y m t ω}
  have hG : MeasurableSet G := by
    apply MeasurableSet.iInter
    intro n
    apply MeasurableSet.iInter
    intro m
    exact Measurable.measurableSet_eqOn_of_continuous (cover.isOpen _)
      (fun ω => (hCont n ω).mono (hSub n m).1) (fun ω => (hCont m ω).mono (hSub n m).2)
      (fun t => (hMeas n t).edist (hMeas m t))
  have hGAE : ∀ᵐ ω ∂μ, ω ∈ G := by
    simp only [G, mem_iInter, mem_ofPred_eq, ae_all_iff]
    intro n m
    have he := indistinguishable_of_edist_modification_on (P := μ) (cover.isOpen (min n m))
      (ae_of_all _ (fun ω => (hCont n ω).mono (hSub n m).1))
      (ae_of_all _ (fun ω => (hCont m ω).mono (hSub n m).2))
      (fun t ht => by
        filter_upwards [hMod n t ((hSub n m).1 ht), hMod m t ((hSub n m).2 ht)] with ω h₁ h₂
        exact edist_eq_zero.mpr (h₁.trans h₂.symm))
    exact he.mono (fun ω h t ht => edist_eq_zero.mp (h t ht))
  have hCover (t : ℝ≥0) : ∃ n, t ∈ U n := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, ⟨by simp, hn.trans (lt_add_one _)⟩⟩
  choose index hIndex using hCover
  let B (t : ℝ≥0) (ω : ℝ → ℝ) := if ω ∈ G then Y (index t) t ω else 0
  refine ⟨B, fun t => (hMeas (index t) t).ite hG measurable_const, fun ω => ?_, fun t => ?_⟩
  · by_cases hω : ω ∈ G
    · refine continuous_iff_continuousAt.mpr fun t => ?_
      let n := index t
      have hU : U n ∈ 𝓝 t := (cover.isOpen n).mem_nhds (hIndex t)
      refine ((hCont n ω).continuousAt hU).congr_of_eventuallyEq ?_
      filter_upwards [hU] with u hu
      have hu' : u ∈ U (min (index u) n) := by
        rcases le_total (index u) n with h | h
        · simpa only [min_eq_left h] using hIndex u
        · simpa only [min_eq_right h] using hu
      have hSame := (show ∀ n m : ℕ, ∀ u ∈ U (min n m), Y n u ω = Y m u ω from by
        simpa only [G, mem_iInter, mem_ofPred_eq] using hω) (index u) n u hu'
      simp only [B, hω, ite_true, hSame]
    · simpa only [B, hω, ite_false] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  · filter_upwards [hGAE, hMod (index t) t (hIndex t)] with ω hw hEq
    simp only [B, hw, ite_true, hEq]

/-- The original two-sided Gaussian covariance is realized on continuous
real-time labels for every nonnegative, rooted, locally Hölder lifetime. -/
theorem exists_continuous_planeSnakeGaussianLaw (X : C(ℝ, ℝ)) (hX : ∀ t, 0 ≤ X t) (h0 : X 0 = 0)
    (hHolder : ∀ n : ℕ, ∃ K : ℝ≥0, HolderOnWith K (1 / 8) X (Icc (-((n : ℝ) + 1)) (n + 1))) :
    ∃ ν : ProbabilityMeasure C(ℝ, ℝ), ∀ J : Finset ℝ,
      HasLaw (fun (Z : C(ℝ, ℝ)) => J.restrict Z) (planeSnakeGaussianFamily X J) ν.toMeasure := by
  obtain ⟨Bpos, hMeasPos, hContPos, hModPos⟩ := exists_continuous_plane_half X hX h0 hHolder (Or.inl rfl)
  obtain ⟨Bneg, hMeasNeg, hContNeg, hModNeg⟩ := exists_continuous_plane_half X hX h0 hHolder (Or.inr rfl)
  let path (ω : ℝ → ℝ) : C(ℝ, ℝ) :=
    ⟨fun t => Bpos t.toNNReal ω - Bpos 0 ω + Bneg (-t).toNNReal ω,
      (((hContPos ω).comp continuous_real_toNNReal).sub continuous_const).add
        ((hContNeg ω).comp (continuous_real_toNNReal.comp continuous_neg))⟩
  have hPath : Measurable path := ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((hMeasPos t.toNNReal).sub (hMeasPos 0)).add (hMeasNeg (-t).toNNReal)
  let μ := (planeSnakeGaussianCoordinateLaw X hX h0).toMeasure
  have hEach (t : ℝ) : ∀ᵐ ω ∂μ, path ω t = ω t := by
    filter_upwards [hModPos t.toNNReal, hModPos 0, hModNeg (-t).toNNReal] with ω hPos hRoot hNeg
    change Bpos t.toNNReal ω - Bpos 0 ω + Bneg (-t).toNNReal ω = ω t
    simp only [hPos, hRoot, hNeg, one_mul, NNReal.coe_zero, neg_mul]
    rcases le_total 0 t with ht | ht
    · rw [Real.coe_toNNReal _ ht, Real.toNNReal_of_nonpos (neg_nonpos.mpr ht), NNReal.coe_zero, neg_zero]
      ring
    · rw [Real.toNNReal_of_nonpos ht, NNReal.coe_zero, Real.coe_toNNReal _ (neg_nonneg.mpr ht), neg_neg]
      ring
  refine ⟨ProbabilityMeasure.map (planeSnakeGaussianCoordinateLaw X hX h0) path, fun J => ?_⟩
  let read (Z : C(ℝ, ℝ)) : J → ℝ := J.restrict Z
  have hRead : Measurable read := measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval _
  refine ⟨hRead.aemeasurable, ?_⟩
  change (μ.map path).map read = _
  rw [Measure.map_map hRead hPath]
  refine (Measure.map_congr ?_).trans (planeSnakeGaussianCoordinateLaw_restrict X hX h0 J).map_eq
  filter_upwards [ae_all_iff.mpr (fun t : J => hEach t)] with ω hω
  exact funext hω

end WP.V5.Brownian.TangentCoding
