import Papers.WP.Proof.HigherOrder.V5GivenSourceOriginGeometry

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.Analysis

/-- One set of true density cutoffs places every origin and small-index
clause on the same already selected source neighborhood. -/
lemma source_common_thresholds (νp νcoeff ρ D a0 : ℝ)
    (hνp : 0 < νp) (hνcoeff : 0 < νcoeff) (hρ : 0 < ρ) (hρx : ρ < xCritical)
    (hD : 0 < D) (ha0 : 0 < a0) :
    ∃ ν0 νstar d η : ℝ, 0 < ν0 ∧ ν0 < νp ∧ 0 < νstar ∧ νstar < ν0 ∧
      νstar ≤ νcoeff ∧ 0 < d ∧ d ≤ ρ/18 ∧ 36*D*d ≤ a0 ∧ 4*d ≤ ρ ∧
      0 < η ∧ η ≤ νstar/2 ∧
      (∀ x ∈ Ioo (0:ℝ) xCritical, Psi x < η → x < d/4) ∧
      (∀ x ∈ Ioo (0:ℝ) xCritical, Psi x ≤ ν0 → x < ρ/2) := by
  let d : ℝ := min (ρ/18) (a0/(36*D))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdρ : d ≤ ρ/18 := min_le_left _ _
  have hda : 36*D*d ≤ a0 := by
    have he := (le_div_iff₀ (by positivity : (0:ℝ)<36*D)).mp (min_le_right (ρ/18) (a0/(36*D)))
    dsimp only [d]
    nlinarith
  have hρh : ρ/2 ∈ Ioo (0:ℝ) xCritical := ⟨by positivity,by linarith⟩
  have hPsiρ := (physical_mean_variance_positive (ρ/2) hρh).1
  let ν0 : ℝ := min (νp/2) (Psi (ρ/2)/2)
  have hν0 : 0 < ν0 := lt_min (by positivity) (by positivity)
  have hν0p : ν0 < νp := (min_le_left _ _).trans_lt (half_lt_self hνp)
  have hν0ρ : ν0 < Psi (ρ/2) := (min_le_right _ _).trans_lt (half_lt_self hPsiρ)
  let νstar : ℝ := min (ν0/2) (νcoeff/2)
  have hνstar : 0 < νstar := lt_min (by positivity) (by positivity)
  have hνstar0 : νstar < ν0 := (min_le_left _ _).trans_lt (half_lt_self hν0)
  have hνstarc : νstar ≤ νcoeff := (min_le_right _ _).trans (by linarith)
  have hdh : d/8 ∈ Ioo (0:ℝ) xCritical := ⟨by positivity,by linarith⟩
  have hPsid := (physical_mean_variance_positive (d/8) hdh).1
  let η : ℝ := min (νstar/2) (Psi (d/8)/2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηstar : η ≤ νstar/2 := min_le_left _ _
  have hηd : η < Psi (d/8) := (min_le_right _ _).trans_lt (half_lt_self hPsid)
  refine ⟨ν0,νstar,d,η,hν0,hν0p,hνstar,hνstar0,hνstarc,hd,hdρ,hda,by linarith,hη,hηstar,?_,?_⟩
  · intro x hx hsmall
    have ht := physical_mean_small_implies_position_small (d/8) η hdh hηd x hx hsmall.le
    linarith
  · intro x hx hsmall
    exact physical_mean_small_implies_position_small (ρ/2) ν0 hρh hν0ρ x hx hsmall

end WP.HigherOrder.V5
