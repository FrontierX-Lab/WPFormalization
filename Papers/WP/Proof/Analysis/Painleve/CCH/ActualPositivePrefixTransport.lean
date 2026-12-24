import Papers.WP.Proof.Analysis.Painleve.CCH.ActualNativePrefixIdentification

/-! Actual local positive-sheet identification at the original entrance.
This local result does not assert continuation along three complete pieces. -/
noncomputable section
namespace WP.Analysis.PainlevePositivePrefix
open Complex Set Filter Metric
open PainleveNativeEnergy PainleveBorel PainleveNativeElliptic PainleveNote9FullDomain
open PainleveEntranceEnergy PainleveEntranceSequence PainleveLogEntrance
open scoped Topology

lemma eventually_eq_of_squares {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z) (hz : f z = g z) (hn : g z ≠ 0)
    (hs : ∀ᶠ u in 𝓝 z, f u ^ 2 = g u ^ 2) : ∀ᶠ u in 𝓝 z, f u = g u := by
  have hsum : f z + g z ≠ 0 := by rw [hz, ← two_mul]; exact mul_ne_zero (by norm_num) hn
  filter_upwards [hs, (hf.add hg).eventually_ne hsum] with u hu hnu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with h | h
  · exact h
  · exact False.elim (hnu (by change f u + g u = 0; rw [h]; ring))

def prefixLocalReference (s u : ℂ) : ℂ := sqrt (nativeCubic u s)
def prefixLocalMovingRoot (x s u S : ℂ) : ℂ :=
  prefixAnchoredRoot (prefixLocalReference s u) x (x * (S - s))

lemma prefixLocalReference_at_base (s : ℂ) :
    prefixLocalReference s (-4) = prefixReferenceRoot 0 s 0 := by
  change sqrt (nativeCubic (-4) s) = positivePieceRoot 0 s 0
  rw [positive_base_root]
  congr 1
  unfold nativeCubic
  ring

set_option maxHeartbeats 800000 in
-- Local inverse transport and root-factor continuity require a larger elaboration budget.
/-- Same actual h, same original energy, same positive initial sheet. The
ordinary local inverse supplies regularity and both exact nonautonomous ODEs. -/
theorem actual_positive_local_inverse (x : ℂ)
    (hx : x / (PainleveNativeActual.action : ℂ) ∈ slitPlane)
    (ha : AnalyticAt ℂ (actualNativeSolution .upper) x)
    (hh : actualNativeSolution .upper x = -4)
    (hs : 0 < (actualNativeEnergy .upper x).im)
    (hv : 0 < (deriv (actualNativeSolution .upper) x).im) :
    let h := actualNativeSolution .upper
    let X := nativeLocalTime h x ha (by intro he; rw [he] at hv; exact lt_irrefl 0 hv)
    let s := actualNativeEnergy .upper x
    X (-4) = x ∧ AnalyticAt ℂ X (-4) ∧
      ∀ᶠ u in 𝓝 (-4), h (X u) = u ∧ AnalyticAt ℂ h (X u) ∧
        deriv h (X u) = prefixLocalMovingRoot x s u (actualNativeEnergy .upper (X u)) ∧
        prefixLocalMovingRoot x s u (actualNativeEnergy .upper (X u)) ≠ 0 ∧
        HasDerivAt X (prefixLocalMovingRoot x s u (actualNativeEnergy .upper (X u)))⁻¹ u ∧
        HasDerivAt (fun v => actualNativeEnergy .upper (X v))
          (-2 * (prefixLocalMovingRoot x s u (actualNativeEnergy .upper (X u)) / X u -
            (392 / 625 : ℂ) / (X u) ^ 4)) u := by
  let h := actualNativeSolution .upper
  have hn : deriv h x ≠ 0 := by intro he; rw [he] at hv; exact lt_irrefl 0 hv
  let X := nativeLocalTime h x ha hn
  let s := actualNativeEnergy .upper x
  have hhh : h x = -4 := hh
  have hcenter : X (-4) = x := by
    simpa only [hhh] using nativeLocalTime_center h x ha hn
  have hXa : AnalyticAt ℂ X (-4) := by
    simpa only [hhh] using nativeLocalTime_analytic h x ha hn
  have hXt : Tendsto X (𝓝 (-4)) (𝓝 x) := by
    simpa only [hcenter] using hXa.continuousAt.tendsto
  have hflow := (actualNativeEnergy_local_flow .upper x hx ha hn).2.2
  rw [hh] at hflow
  have hreg := nativeLocalTime_flow h x ha hn
  rw [hhh] at hreg
  let r := prefixLocalReference s
  let v := fun u => deriv h (X u)
  let E := fun u => actualNativeEnergy .upper (X u)
  let R := fun u => prefixLocalMovingRoot x s u (E u)
  have hr0 : r (-4) = deriv h x := by
    change prefixLocalReference s (-4) = deriv h x
    rw [prefixLocalReference_at_base]
    exact (actual_positive_entrance_sheet hh hs hv).symm
  have hrn : r (-4) ≠ 0 := by rw [hr0]; exact hn
  have hrc : ContinuousAt r (-4) := by
    have hp : ContinuousAt (fun u : ℂ => nativeCubic u s) (-4) := by
      unfold nativeCubic
      fun_prop
    have him : 0 < (nativeCubic (-4) s).im := by
      change 0 < (nativeCubic (-4) (actualNativeEnergy .upper x)).im
      norm_num [nativeCubic]
      exact hs
    exact (Complex.continuousAt_sqrt (z := nativeCubic (-4) s) (Or.inr him.ne')).comp
      (f := fun u : ℂ => nativeCubic u s) hp
  have hvc : ContinuousAt v (-4) := by
    change Tendsto v (𝓝 (-4)) (𝓝 (v (-4)))
    have hv0 : v (-4) = deriv h x := by dsimp [v]; rw [hcenter]
    rw [hv0]
    exact ha.deriv.continuousAt.tendsto.comp hXt
  have hEc : ContinuousAt E (-4) := by
    change Tendsto E (𝓝 (-4)) (𝓝 (E (-4)))
    have hEbase : E (-4) = actualNativeEnergy .upper x := by dsimp [E]; rw [hcenter]
    rw [hEbase]
    exact (nativeEnergy_analyticAt ha).continuousAt.tendsto.comp hXt
  have hE0 : E (-4) = s := by dsimp [E]; rw [hcenter]
  have hx0 : x ≠ 0 := PainleveNativeActual.slit_input_ne_zero hx
  have hqc : ContinuousAt (fun u => x * (E u - s) / (x * r u ^ 2)) (-4) :=
    (continuousAt_const.mul (hEc.sub continuousAt_const)).div
      (continuousAt_const.mul (hrc.pow 2)) (mul_ne_zero hx0 (pow_ne_zero 2 hrn))
  have hq0 : x * (E (-4) - s) / (x * r (-4) ^ 2) = 0 := by rw [hE0]; simp
  have hRc : ContinuousAt R (-4) := by
    have hc : ContinuousAt prefixRootFactor (x * (E (-4) - s) / (x * r (-4) ^ 2)) := by
      rw [hq0]
      exact prefixRootFactor_continuousAt_zero
    change ContinuousAt
      (fun u => r u * prefixRootFactor (x * (E u - s) / (x * r u ^ 2))) (-4)
    exact hrc.mul (hc.comp (f := fun u => x * (E u - s) / (x * r u ^ 2)) hqc)
  have hR0 : R (-4) = deriv h x := by
    change prefixAnchoredRoot (r (-4)) x (x * (E (-4) - s)) = _
    rw [hE0, sub_self, mul_zero, prefixAnchoredRoot_zero, hr0]
  have hsquare : ∀ᶠ u in 𝓝 (-4), v u ^ 2 = R u ^ 2 := by
    filter_upwards [hflow, hrc.eventually_ne hrn] with u hu hru
    change deriv h (X u) ^ 2 = prefixAnchoredRoot (r u) x (x * (E u - s)) ^ 2
    rw [prefixAnchoredRoot_square hru hx0]
    have hr : r u ^ 2 = nativeCubic u s := Complex.cpow_ofNat_inv_pow _ 2
    rw [hr, hu.2.2.2]
    dsimp [E]
    unfold nativeCubic
    field_simp
    ring
  have hveq : ∀ᶠ u in 𝓝 (-4), v u = R u := eventually_eq_of_squares hvc hRc
    (by dsimp [v]; rw [hcenter, hR0]) (by rw [hR0]; exact hn) hsquare
  refine ⟨hcenter, hXa, ?_⟩
  filter_upwards [hflow, hreg, hveq] with u hu hru heq
  change deriv h (X u) = R u at heq
  refine ⟨hu.1, hru.2.1, heq, ?_, ?_, ?_⟩
  · change R u ≠ 0
    rw [← heq]
    exact hru.2.2.1
  · change HasDerivAt X (R u)⁻¹ u
    rw [← heq]
    exact hu.2.1
  · change HasDerivAt E (-2 * (R u / X u - (392 / 625 : ℂ) / (X u) ^ 4)) u
    rw [← heq]
    exact hu.2.2.1

/-- A no-input producer attaches this positive-sheet ordinary inverse to the
same original-index entrance sequence. Full three-piece continuation is open. -/
theorem exists_actual_positive_local_prefix :
    ∃ w x : ℕ → ℂ, ∃ N : ℕ,
      (∀ n, x n = windowPoint n (w n)) ∧ Tendsto w atTop (𝓝 entryCenter) ∧
      Tendsto (fun n => ‖x n‖) atTop atTop ∧
      ∀ n, N ≤ n → ∃ X : ℂ → ℂ,
        X (-4) = x n ∧ AnalyticAt ℂ X (-4) ∧
        ∀ᶠ u in 𝓝 (-4), actualNativeSolution .upper (X u) = u ∧
          AnalyticAt ℂ (actualNativeSolution .upper) (X u) ∧
          deriv (actualNativeSolution .upper) (X u) =
            prefixLocalMovingRoot (x n) (actualNativeEnergy .upper (x n)) u
              (actualNativeEnergy .upper (X u)) ∧
          HasDerivAt X (deriv (actualNativeSolution .upper) (X u))⁻¹ u ∧
          HasDerivAt (fun v => actualNativeEnergy .upper (X v))
            (-2 * (deriv (actualNativeSolution .upper) (X u) / X u -
              (392 / 625 : ℂ) / (X u) ^ 4)) u := by
  obtain ⟨w, x, N, hx, hw, hnorm, _, hdata⟩ := exists_actual_positive_prefix_initial_data
  refine ⟨w, x, N, hx, hw, hnorm, ?_⟩
  intro n hn
  obtain ⟨ha, hh, hs, _hsheet, him, hv⟩ := hdata n hn
  have hslit : x n / (PainleveNativeActual.action : ℂ) ∈ slitPlane := by
    right
    simpa only [Complex.div_ofReal_im] using
      div_ne_zero him.ne PainleveNativeActual.action_pos.ne'
  have H := actual_positive_local_inverse (x n) hslit ha hh hs.1 hv
  dsimp only at H
  refine ⟨_, H.1, H.2.1, ?_⟩
  filter_upwards [H.2.2] with u hu
  refine ⟨hu.1, hu.2.1, hu.2.2.1, ?_, ?_⟩
  · rw [hu.2.2.1]
    exact hu.2.2.2.2.1
  · rw [hu.2.2.1]
    exact hu.2.2.2.2.2

end WP.Analysis.PainlevePositivePrefix
