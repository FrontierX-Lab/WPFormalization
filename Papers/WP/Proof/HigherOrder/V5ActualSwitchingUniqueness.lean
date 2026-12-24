import Papers.WP.Proof.HigherOrder.V5SameSourceSwitchingEstimate

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma switching_parameter_interval (νstar Y : ℝ) (hν : 0 < νstar)
    (hY : Y ∈ Icc (densityY νstar) (densityY (2*νstar))) :
    νstar/2 ≤ Psi (XR Y) ∧ Psi (XR Y) ≤ νstar := by
  have hlo := densityY_spec νstar hν.le
  have hhi := densityY_spec (2*νstar) (by positivity)
  have hYbranch : Y ∈ Ico (0:ℝ) y₀ := ⟨hlo.1.1.trans hY.1,hY.2.trans_lt hhi.1.2⟩
  have hdlo := density_strictMonoOn.monotoneOn hlo.1 hYbranch hY.1
  have hdhi := density_strictMonoOn.monotoneOn hYbranch hhi.1 hY.2
  rw [hlo.2] at hdlo
  rw [hhi.2] at hdhi
  unfold Psi
  rw [inverseY_eq_of_root _ _ hYbranch.2.le rfl]
  constructor <;> linarith

/-- Continuity and the genuine genus/cusp lattice turn the prescribed
strictly lower-order switching estimate into equality on the closed overlap. -/
lemma actual_switching_uniqueness (p : ℕ) (νstar H : ℝ) (hν : 0 < νstar)
    (A B : ℕ → ℝ → ℂ)
    (hA : ∀ j,ContinuousOn (A j) (Icc (densityY νstar) (densityY (2*νstar))))
    (hB : ∀ j,ContinuousOn (B j) (Icc (densityY νstar) (densityY (2*νstar))))
    (hEstimate : ∀ j : ℕ,
      (∀ i < j,∀ Y ∈ Icc (densityY νstar) (densityY (2*νstar)),A i Y=B i Y) →
      ∃ Cj Hj : ℝ,0 < Cj ∧ H ≤ Hj ∧ ∀ g k : ℕ,Stable g p →
        Hj ≤ (complexity g p:ℝ) → νstar/2 ≤ (k:ℝ)/(complexity g p:ℝ) →
        (k:ℝ)/(complexity g p:ℝ) ≤ νstar →
        ‖A j (densityY (2*(k:ℝ)/(complexity g p:ℝ)))-
          B j (densityY (2*(k:ℝ)/(complexity g p:ℝ)))‖ ≤ Cj/(complexity g p:ℝ)) :
    ∀ j Y,Y ∈ Icc (densityY νstar) (densityY (2*νstar)) → A j Y=B j Y := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨Cj,Hj,_hCj,_hHj,hStep⟩ := hEstimate j ih
    have hopen : EqOn (A j) (B j) (Ioo (densityY νstar) (densityY (2*νstar))) := by
      intro Y hY
      obtain ⟨hlim,hev⟩ := actual_switching_lattice p νstar Hj Y hν hY
      have hmem : ∀ᶠ g : ℕ in atTop,latticeParameter p Y g ∈
          Icc (densityY νstar) (densityY (2*νstar)) := hev.mono fun _ hg=>⟨hg.2.2.2.1.1.le,hg.2.2.2.1.2.le⟩
      have htWithin := tendsto_nhdsWithin_iff.mpr ⟨hlim,hmem⟩
      have htA := (hA j Y ⟨hY.1.le,hY.2.le⟩).tendsto.comp htWithin
      have htB := (hB j Y ⟨hY.1.le,hY.2.le⟩).tendsto.comp htWithin
      have htNorm := (htA.sub htB).norm
      have hzero := (complexity_real_tendsto_atTop p).const_div_atTop Cj
      have hbound : ∀ᶠ g : ℕ in atTop,
          ‖A j (latticeParameter p Y g)-B j (latticeParameter p Y g)‖ ≤ Cj/(complexity g p:ℝ) := by
        filter_upwards [hev] with g hg
        have hh : 0 < (complexity g p:ℝ) := by
          exact_mod_cast (show 0 < complexity g p by unfold Stable complexity at *;omega)
        have hRatio := switching_parameter_interval νstar (latticeParameter p Y g) hν
          ⟨hg.2.2.2.1.1.le,hg.2.2.2.1.2.le⟩
        have he : (latticeCuspIndex p Y g:ℝ)/(complexity g p:ℝ)=Psi (XR (latticeParameter p Y g)) := by
          apply (div_eq_iff hh.ne').mpr
          exact hg.2.2.2.2.symm.trans (mul_comm _ _)
        rw [←he] at hRatio
        exact hStep g (latticeCuspIndex p Y g) hg.1 hg.2.1 hRatio.1 hRatio.2
      have hn : ‖A j Y-B j Y‖ ≤ 0 := le_of_tendsto_of_tendsto htNorm hzero hbound
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
    have hlt : densityY νstar < densityY (2*νstar) :=
      chain_densityY_strictMonoOn hν.le (by change 0 ≤ 2*νstar;positivity) (by linarith)
    exact hopen.of_subset_closure (hA j) (hB j) Ioo_subset_Icc_self
      (by rw [closure_Ioo hlt.ne])

end WP.HigherOrder.V5
