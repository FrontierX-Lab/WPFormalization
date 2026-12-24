import Papers.WP.Proof.Analysis.Painleve.CCH.CompactSlowFlow

/-! Actual compact returns and a uniform macroscopic finite recursion. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveBulkAdiabatic
open Complex Set Filter Metric MeasureTheory
open PainleveFiniteBulk PainleveNearZeroReturn PainleveCompactReturn PainlevePositivePrefix
open PainlevePositiveSuffix PainleveCriticalSegment PainleveNativeElliptic
open PainleveNote9FullDomain PainleveNativeActual PainleveNativeEnergy PainleveOriginalContour
open PainleveBorel
open scoped Topology NNReal

abbrev upperEnergy (x : ℂ) : ℂ := actualNativeEnergy .upper x

def OrdinaryUpperEntrance (x : ℂ) : Prop :=
  AnalyticAt ℂ (actualNativeSolution .upper) x ∧ actualNativeSolution .upper x = -4 ∧
    deriv (actualNativeSolution .upper) x = positivePieceRoot 0 (upperEnergy x) 0

/-- This is an output of the proved actual supplier, including the literal seven-piece witness. -/
structure ActualCompactStep (C : ℝ) (x y : ℂ) : Prop where
  cycle : ∃ a M : ℝ, ∃ f : Fin 7 → PrefixSpace, 0 < a ∧ 0 < M ∧
    IsActualCompactCycle a M (upperEnergy x) x f ∧ y = prefixCurveX x (f 6) 1
  ordinary : OrdinaryUpperEntrance y
  nontrivial : y ≠ x
  time : ‖y - x - positiveNote9ReciprocalPeriod (upperEnergy x) -
    positiveTimeCorrection (upperEnergy x) / x‖ ≤ C / ‖x‖ ^ 2
  energy : ‖upperEnergy y - upperEnergy x + 2 * positiveNote9Period (upperEnergy x) / x -
    2 * positiveNote9Period (upperEnergy x) * positiveNote9ReciprocalPeriod (upperEnergy x) /
      x ^ 2‖ ≤ C / ‖x‖ ^ 3
  correctedQ : ‖y * positiveNote9Period (upperEnergy y) -
    x * positiveNote9Period (upperEnergy x) +
      compactReturnLineIntegral (upperEnergy x) (upperEnergy y) / 2‖ ≤ C / ‖x‖ ^ 2

lemma norm_le_three (e u v : ℂ) : ‖e‖ ≤ ‖e - u - v‖ + ‖u‖ + ‖v‖ := by
  calc
    ‖e‖ = ‖(e - u - v) + u + v‖ := by congr 1; ring
    _ ≤ ‖(e - u - v) + u‖ + ‖v‖ := norm_add_le _ _
    _ ≤ ‖e - u - v‖ + ‖u‖ + ‖v‖ := by gcongr; exact norm_add_le _ _

lemma static_time_correction_bound {H : ℝ} (hH : 1 ≤ H) {s : ℂ}
    (hs : s ∈ compactReturnDomain) (hb : ∀ i, ‖compactStaticData s i‖ ≤ H) :
    ‖positiveTimeCorrection s‖ ≤ 2 * H ^ 3 := by
  rw [positiveTimeCorrection_identity (compactReturnDomain_subset hs)]
  have hJ : ‖positiveNote9Period s‖ ≤ H := hb 0
  have hk : ‖nativeRho s‖ ≤ H := hb 2
  have hB : ‖positiveBasePF s‖ ≤ H := hb 3
  apply (norm_add_le _ _).trans
  simp only [norm_div, norm_mul, norm_pow]
  norm_num
  have h₁ : ‖positiveNote9Period s‖ * ‖positiveBasePF s‖ ≤ H ^ 2 := by
    simpa only [pow_two] using mul_le_mul hJ hB (norm_nonneg _) (by linarith)
  have h₂ : ‖nativeRho s‖ * ‖positiveNote9Period s‖ ^ 2 ≤ H ^ 3 := by
    calc
      _ ≤ H * H ^ 2 := mul_le_mul hk (pow_le_pow_left₀ (norm_nonneg _) hJ 2)
        (sq_nonneg _) (by linarith)
      _ = _ := by ring
  nlinarith [mul_nonneg (show 0 ≤ H by linarith) (show 0 ≤ H - 1 by linarith)]

lemma compact_step_rough_bounds {H C : ℝ} (hH : 1 ≤ H) (hC : 0 ≤ C)
    {x y : ℂ} (hx : 1 ≤ ‖x‖) (hstep : ActualCompactStep C x y)
    (hJ : ‖positiveNote9Period (upperEnergy x)‖ ≤ H)
    (hL : ‖positiveNote9ReciprocalPeriod (upperEnergy x)‖ ≤ H)
    (hCX : ‖positiveTimeCorrection (upperEnergy x)‖ ≤ 2 * H ^ 3) :
    ‖y - x‖ ≤ H + 2 * H ^ 3 + C ∧
    ‖upperEnergy y - upperEnergy x‖ ≤ (2 * H + 2 * H ^ 2 + C) / ‖x‖ := by
  have hxp : 0 < ‖x‖ := by linarith
  have hx₂ : 1 ≤ ‖x‖ ^ 2 := by nlinarith
  have hC₂ : C / ‖x‖ ^ 2 ≤ C := (div_le_self hC hx₂)
  constructor
  · have hn := norm_le_three (y - x) (positiveNote9ReciprocalPeriod (upperEnergy x))
      (positiveTimeCorrection (upperEnergy x) / x)
    have he := hstep.time
    have hq : ‖positiveTimeCorrection (upperEnergy x) / x‖ ≤ 2 * H ^ 3 := by
      rw [norm_div]
      exact (div_le_self (norm_nonneg _) hx).trans hCX
    linarith
  · let J := positiveNote9Period (upperEnergy x)
    let L := positiveNote9ReciprocalPeriod (upperEnergy x)
    have hn := norm_le_three (upperEnergy y - upperEnergy x) (-2 * J / x)
      (2 * J * L / x ^ 2)
    have he : ‖upperEnergy y - upperEnergy x - -2 * J / x -
        2 * J * L / x ^ 2‖ ≤ C / ‖x‖ ^ 3 := by
      convert hstep.energy using 1
      congr 1
      dsimp [J, L]
      ring
    have hq₁ : ‖-2 * J / x‖ ≤ 2 * H / ‖x‖ := by
      rw [norm_div, norm_mul]
      norm_num
      gcongr
    have hq₂ : ‖2 * J * L / x ^ 2‖ ≤ 2 * H ^ 2 / ‖x‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_pow]
      norm_num
      have hp : ‖J‖ * ‖L‖ ≤ H ^ 2 := by
        simpa only [pow_two] using mul_le_mul hJ hL (norm_nonneg _) (by linarith)
      apply (div_le_iff₀ (sq_pos_of_pos hxp)).mpr
      have hdiv : 2 * H ^ 2 ≤ 2 * H ^ 2 * ‖x‖ := by nlinarith [sq_nonneg H]
      calc
        2 * ‖J‖ * ‖L‖ ≤ 2 * H ^ 2 := by linarith
        _ ≤ 2 * H ^ 2 / ‖x‖ * ‖x‖ ^ 2 := by
          convert hdiv using 1
          field_simp
    have hq₃ : C / ‖x‖ ^ 3 ≤ C / ‖x‖ := by
      apply div_le_div_of_nonneg_left hC hxp
      nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx₂)]
    calc
      _ ≤ C / ‖x‖ + 2 * H / ‖x‖ + 2 * H ^ 2 / ‖x‖ := by linarith
      _ = _ := by ring

theorem exists_actual_compact_step_supplier {ζ : ℝ} (hζ : 0 < ζ)
    (hζsmall : ζ ≤ 1 / 16) : ∃ T R C V : ℝ,
    1 ≤ T ∧ 0 < R ∧ 0 < C ∧ 0 < V ∧
      ∀ x : ℂ, upperEnergy x ∈ bulkOuter ζ → T ≤ ‖x‖ → x.im < -(R + 1) →
        OrdinaryUpperEntrance x → ∃ y : ℂ, ActualCompactStep C x y ∧
          ‖y - x‖ ≤ V ∧ ‖upperEnergy y - upperEnergy x‖ ≤ V / ‖x‖ := by
  have hK := bulkOuter_compact ζ
  have hsub := bulkOuter_domain hζ hζsmall
  obtain ⟨a, M, R, T, C, ha, hM, hR, hT, hC, hsupplier⟩ :=
    exists_actual_compact_positive_return (bulkOuter ζ) hK hsub
  obtain ⟨H, hHb⟩ := hK.exists_bound_of_continuousOn
    (compactStaticData_continuous.mono (hsub.trans compactReturnDomain_subset))
  let H' := max H 1
  let V := (H' + 2 * H' ^ 3 + C) + (2 * H' + 2 * H' ^ 2 + C) + 1
  have hH' : 1 ≤ H' := le_max_right _ _
  have hpos : 0 < V := by dsimp [V]; positivity
  refine ⟨max T 1, R, C, V, le_max_right _ _, by rw [hR]; positivity, hC, hpos, ?_⟩
  intro x hx hTx hix hox
  have hx₁ : 1 ≤ ‖x‖ := (le_max_right T 1).trans hTx
  obtain ⟨f, hcycle, hne, hregular, hval, _hdomain, hderiv, _hfirst,
    htime, henergy, _hQ, hQcorrected⟩ := hsupplier (upperEnergy x) x hx
      ((le_max_left _ _).trans hTx) hix hox.1 hox.2.1 hox.2.2
  let y := prefixCurveX x (f 6) 1
  have hstep : ActualCompactStep C x y :=
    ⟨⟨a, M, f, ha, hM, hcycle, rfl⟩, ⟨hregular, hval, hderiv⟩,
      hne, htime, henergy, hQcorrected⟩
  have hb (i : Fin 4) : ‖compactStaticData (upperEnergy x) i‖ ≤ H' :=
    (norm_le_pi_norm _ i).trans ((hHb _ hx).trans (le_max_left _ _))
  obtain ⟨hX, hS⟩ := compact_step_rough_bounds hH' hC.le hx₁ hstep (hb 0) (hb 1)
    (static_time_correction_bound hH' (hsub hx) hb)
  refine ⟨y, hstep, hX.trans ?_, hS.trans ?_⟩
  · dsimp [V]
    have hp : 0 ≤ 2 * H' + 2 * H' ^ 2 + C := by positivity
    linarith
  · apply div_le_div_of_nonneg_right _ (norm_nonneg x)
    dsimp [V]
    have hp : 0 ≤ H' + 2 * H' ^ 3 + C := by positivity
    linarith

def CompactAdmissible (ζ T R : ℝ) (x : ℂ) : Prop :=
  upperEnergy x ∈ bulkOuter ζ ∧ T ≤ ‖x‖ ∧ x.im < -(R + 1) ∧ OrdinaryUpperEntrance x

theorem exists_actual_compact_next {ζ : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16) :
    ∃ (T R C V : ℝ) (next : ℂ → ℂ), 1 ≤ T ∧ 0 < R ∧ 0 < C ∧ 0 < V ∧
      (∀ x, CompactAdmissible ζ T R x → ActualCompactStep C x (next x) ∧
        ‖next x - x‖ ≤ V ∧ ‖upperEnergy (next x) - upperEnergy x‖ ≤ V / ‖x‖) ∧
      (∀ x, ¬CompactAdmissible ζ T R x → next x = x) := by
  classical
  obtain ⟨T, R, C, V, hT, hR, hC, hV, hs⟩ := exists_actual_compact_step_supplier hζ hζsmall
  let next := fun x : ℂ => if h : CompactAdmissible ζ T R x then
    Classical.choose (hs x h.1 h.2.1 h.2.2.1 h.2.2.2) else x
  refine ⟨T, R, C, V, next, hT, hR, hC, hV, ?_, ?_⟩
  · intro x hx
    simpa only [next, dite_eq_left hx] using
      Classical.choose_spec (hs x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2)
  · intro x hx
    simp only [next, dite_eq_right hx]

def compactOrbit (next : ℂ → ℂ) (x : ℂ) (k : ℕ) : ℂ := next^[k] x

lemma compactOrbit_zero (next : ℂ → ℂ) (x : ℂ) : compactOrbit next x 0 = x := rfl

lemma compactOrbit_succ (next : ℂ → ℂ) (x : ℂ) (k : ℕ) :
    compactOrbit next x (k + 1) = next (compactOrbit next x k) :=
  Function.iterate_succ_apply' next k x

lemma compact_prefix_guard {ζ a V T R ρ : ℝ} (hζ : 0 < ζ)
    (hV : 0 < V) (hR : 0 < R) (hρ : 0 < ρ)
    (hTρ : 2 * T ≤ ρ) (hRρ : 16 * (R + 2) ≤ ρ)
    (haV : a * V ≤ flowRadius ζ / 8) {x y : ℂ}
    (hx : ‖x‖ = ρ) (hix : x.im ≤ -ρ / 4) (hs : upperEnergy x ∈ fixedBulkCompact ζ)
    (hoy : OrdinaryUpperEntrance y) (k : ℕ) (hk : (k : ℝ) ≤ a * ρ)
    (hX : ‖y - x‖ ≤ k * V) (hS : ‖upperEnergy y - upperEnergy x‖ ≤ 2 * k * V / ρ) :
    CompactAdmissible ζ T R y ∧ ρ / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ρ ∧ y.im ≤ -ρ / 8 := by
  have hr : flowRadius ζ ≤ 1 / 8 := min_le_right _ _
  have hkr : (k : ℝ) * V ≤ a * ρ * V := mul_le_mul_of_nonneg_right hk hV.le
  have hdisp : ‖y - x‖ ≤ ρ / 64 := by
    have hh := mul_le_mul_of_nonneg_right haV hρ.le
    nlinarith
  have hnorm₀ : ρ / 2 ≤ ‖y‖ := by
    have hh := norm_le_norm_add_norm_sub y x
    rw [hx] at hh
    linarith
  have hnorm₁ : ‖y‖ ≤ 2 * ρ := by
    have hh := norm_le_norm_add_norm_sub x y
    rw [hx, norm_sub_rev] at hh
    linarith
  have him : y.im ≤ -ρ / 8 := by
    have hh := (abs_le.mp ((Complex.abs_im_le_norm (y - x)).trans hdisp)).2
    simp only [Complex.sub_im] at hh
    linarith
  have henergy : upperEnergy y ∈ bulkOuter ζ := by
    apply fixedBulk_ball_outer hζ
      (show flowRadius ζ ≤ ζ / 4 from min_le_left _ _) hs
    have hh := (div_le_iff₀ hρ).mpr
      (show 2 * (k : ℝ) * V ≤ flowRadius ζ * ρ by
        have hprod := mul_le_mul_of_nonneg_right haV hρ.le
        nlinarith [le_of_lt (flowRadius_pos hζ)])
    exact hS.trans hh
  exact ⟨⟨henergy, by linarith, by linarith, hoy⟩, hnorm₀, hnorm₁, him⟩

theorem actual_compact_prefix_bounds {ζ a V T R C ρ : ℝ} (hζ : 0 < ζ)
    (hV : 0 < V) (hR : 0 < R) (hρ : 0 < ρ)
    (hTρ : 2 * T ≤ ρ) (hRρ : 16 * (R + 2) ≤ ρ)
    (haV : a * V ≤ flowRadius ζ / 8) (next : ℂ → ℂ)
    (hn : ∀ y, CompactAdmissible ζ T R y → ActualCompactStep C y (next y) ∧
      ‖next y - y‖ ≤ V ∧ ‖upperEnergy (next y) - upperEnergy y‖ ≤ V / ‖y‖)
    {x : ℂ} (hx : ‖x‖ = ρ) (hix : x.im ≤ -ρ / 4)
    (hs : upperEnergy x ∈ fixedBulkCompact ζ) (hox : OrdinaryUpperEntrance x)
    (m : ℕ) (hm : (m : ℝ) ≤ a * ρ) :
    (∀ k ≤ m, OrdinaryUpperEntrance (compactOrbit next x k) ∧
      ‖compactOrbit next x k - x‖ ≤ k * V ∧
      ‖upperEnergy (compactOrbit next x k) - upperEnergy x‖ ≤ 2 * k * V / ρ) ∧
    (∀ k ≤ m, CompactAdmissible ζ T R (compactOrbit next x k) ∧
      ρ / 2 ≤ ‖compactOrbit next x k‖ ∧ ‖compactOrbit next x k‖ ≤ 2 * ρ ∧
        (compactOrbit next x k).im ≤ -ρ / 8) ∧
    (∀ k < m, ActualCompactStep C (compactOrbit next x k) (compactOrbit next x (k + 1))) := by
  have hb : ∀ k ≤ m, OrdinaryUpperEntrance (compactOrbit next x k) ∧
      ‖compactOrbit next x k - x‖ ≤ k * V ∧
      ‖upperEnergy (compactOrbit next x k) - upperEnergy x‖ ≤ 2 * k * V / ρ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨hox, by simp [compactOrbit], by simp [compactOrbit]⟩
    | succ k ih =>
      intro hkm
      obtain ⟨ho, hX, hS⟩ := ih (by omega)
      have hk : (k : ℝ) ≤ a * ρ :=
        (show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast (show k ≤ m by omega)).trans hm
      obtain ⟨hg, hlow, _hupp, _him⟩ := compact_prefix_guard hζ hV hR hρ hTρ hRρ
        haV hx hix hs ho k hk hX hS
      obtain ⟨hst, hdx, hds⟩ := hn _ hg
      rw [compactOrbit_succ]
      refine ⟨hst.ordinary, ?_, ?_⟩
      · have hh := norm_add_le (next (compactOrbit next x k) - compactOrbit next x k)
          (compactOrbit next x k - x)
        rw [sub_add_sub_cancel] at hh
        push_cast
        linarith
      · have hh := norm_add_le
          (upperEnergy (next (compactOrbit next x k)) - upperEnergy (compactOrbit next x k))
          (upperEnergy (compactOrbit next x k) - upperEnergy x)
        rw [sub_add_sub_cancel] at hh
        have hp : 0 < ‖compactOrbit next x k‖ := lt_of_lt_of_le (by positivity) hlow
        have hfrac : V / ‖compactOrbit next x k‖ ≤ 2 * V / ρ := by
          apply (div_le_iff₀ hp).mpr
          have heq : 2 * V / ρ * (ρ / 2) = V := by field_simp
          calc
            V = 2 * V / ρ * (ρ / 2) := heq.symm
            _ ≤ 2 * V / ρ * ‖compactOrbit next x k‖ := by gcongr
        calc
          _ ≤ 2 * V / ρ + 2 * (k : ℝ) * V / ρ := by linarith
          _ = _ := by push_cast; ring
  refine ⟨hb, ?_, ?_⟩
  · intro k hk
    exact compact_prefix_guard hζ hV hR hρ hTρ hRρ haV hx hix hs (hb k hk).1 k
      ((show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hk).trans hm) (hb k hk).2.1 (hb k hk).2.2
  · intro k hk
    have hkm : k ≤ m := by omega
    have hg := compact_prefix_guard hζ hV hR hρ hTρ hRρ haV hx hix hs (hb k hkm).1 k
      ((show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hkm).trans hm) (hb k hkm).2.1 (hb k hkm).2.2
    simpa only [compactOrbit_succ] using (hn _ hg.1).1

end WP.Analysis.PainleveBulkAdiabatic

