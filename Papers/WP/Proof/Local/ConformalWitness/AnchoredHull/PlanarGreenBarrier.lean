import Papers.WP.Proof.External.V5HarmonicMaximum
import Mathlib.Topology.DiscreteSubset

/-! Logarithmic barriers at the finitely many punctures in each bounded
annulus give the plane obstruction directly. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set Filter Metric InnerProductSpace
open scoped Topology BigOperators

namespace WP.V5.Local.ConformalWitness.AnchoredHull

/-- Real harmonicity is preserved by a holomorphic coordinate map. -/
theorem harmonicAt_comp_analyticAt {f : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f (g z)) (hg : AnalyticAt ℂ g z) : HarmonicAt (f ∘ g) z := by
  obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt f) (g z) hf
  have hH : HarmonicOnNhd f (ball (g z) r) := fun w hw => hR hw
  obtain ⟨F,hF,hEq⟩ := hH.exists_analyticOnNhd_ball_re_eq
  have hG := (hF (g z) (mem_ball_self hr)).comp hg
  have hAt := AnalyticAt.harmonicAt_re hG
  have hLoc : (fun w => ((F ∘ g) w).re) =ᶠ[𝓝 z] f ∘ g := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (ball_mem_nhds (g z) hr)] with w hw
    exact hEq hw
  exact (harmonicAt_congr_nhds hLoc).mp hAt

private theorem harmonicAt_log_dist (x o : ℂ) (hx : x ≠ o) :
    HarmonicAt (fun w => Real.log (dist w o)) x := by
  have h : AnalyticAt ℂ (fun w : ℂ => w - o) x := analyticAt_id.sub analyticAt_const
  simpa only [dist_eq_norm] using h.harmonicAt_log_norm (sub_ne_zero.mpr hx)

/-- Logarithmic comparison on a bounded original round annulus. Closed
discrete punctures are excluded by the zeros of a polynomial barrier. -/
theorem harmonic_annulus_logarithmic_lower_bound
    (P : Set ℂ) (hPc : IsClosed P) (hPd : IsDiscrete P)
    (o : ℂ) (f : ℂ → ℝ)
    (hH : ∀ x ∉ P, x ≠ o → HarmonicAt f x)
    (hN : ∀ x ∉ P, x ≠ o → 0 ≤ f x)
    (r R m : ℝ) (hr : 0 < r) (hR : r < R) (hm : 0 ≤ m)
    (hInner : ∀ x ∉ P, dist x o = r → m ≤ f x)
    (z : ℂ) (hzP : z ∉ P) (hzr : r < dist z o) (hzR : dist z o < R) :
    m * ((Real.log R - Real.log (dist z o)) / (Real.log R - Real.log r)) ≤ f z := by
  classical
  have hRpos : 0 < R := hr.trans hR
  let L := Real.log R - Real.log r
  have hL : 0 < L := sub_pos.mpr (Real.strictMonoOn_log hr hRpos hR)
  let rad (x : ℂ) : ℝ := m * ((Real.log R - Real.log (dist x o)) / L)
  have hRad_le (x : ℂ) (hx : r ≤ dist x o) : rad x ≤ m := by
    have h := Real.log_le_log hr hx
    have hRatio : (Real.log R - Real.log (dist x o)) / L ≤ 1 := by
      apply (div_le_iff₀ hL).mpr
      dsimp [L]
      linarith only [h]
    exact (mul_le_mul_of_nonneg_left hRatio hm).trans_eq (mul_one m)
  let T := P ∩ closedBall o R
  have hT : T.Finite := ((isCompact_closedBall o R).inter_left hPc).finite
    (hPd.mono inter_subset_left)
  let E := hT.toFinset
  have hE (p : ℂ) : p ∈ E ↔ p ∈ P ∧ dist p o ≤ R := by
    rw [Set.Finite.mem_toFinset]
    rfl
  let F (x : ℂ) : ℂ := ∏ p ∈ E, (x-p) / (↑(2*R) : ℂ)
  have hDen : (↑(2*R) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hFF (x : ℂ) : AnalyticAt ℂ F x := by
    change AnalyticAt ℂ (fun x : ℂ => ∏ p ∈ E, (x-p) / (↑(2*R) : ℂ)) x
    fun_prop
  have hCont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hFF x).continuousAt
  have hF0 (x : ℂ) (hxP : x ∈ P) (hxR : dist x o ≤ R) : F x = 0 := by
    apply Finset.prod_eq_zero ((hE x).mpr ⟨hxP,hxR⟩)
    simp
  have hF1 (x : ℂ) (hxR : dist x o ≤ R) : ‖F x‖ ≤ 1 := by
    dsimp only [F]
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro p hp
    have hpR : dist p o ≤ R := ((hE p).mp hp).2
    have hxp := dist_triangle_right x p o
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← dist_eq_norm]
    apply (div_le_iff₀ (show 0 < 2*R by positivity)).mpr
    linarith only [hxR,hpR,hxp]
  have hFz : F z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact div_ne_zero (sub_ne_zero.mpr (fun h => hzP (h.symm ▸ ((hE p).mp hp).1))) hDen
  let B (x : ℂ) := Real.log ‖F x‖
  have hB (x : ℂ) (hxR : dist x o ≤ R) (hx0 : F x ≠ 0) : B x ≤ 0 :=
    (Real.log_le_log (norm_pos_iff.mpr hx0) (hF1 x hxR)).trans_eq Real.log_one
  by_contra! h
  change f z < rad z at h
  obtain ⟨ε,hxGap⟩ := exists_pos_mul_lt (sub_pos.mpr h) |B z|
  have hε : 0 < ε := hxGap.1
  have hPositive : 0 < rad z + ε * B z - f z := by
    have hh := mul_le_mul_of_nonneg_left (neg_abs_le (B z)) hε.le
    rw [mul_neg] at hh
    rw [mul_comm] at hxGap
    linarith only [hxGap.2,hh]
  let t := Real.exp (-(m+1)/ε)
  have ht : 0 < t := Real.exp_pos _
  have hTlog : Real.log t = -(m+1)/ε := Real.log_exp _
  have hzF : t < ‖F z‖ := by
    by_contra! hzle
    have hlog := Real.log_le_log (norm_pos_iff.mpr hFz) hzle
    change B z ≤ Real.log t at hlog
    rw [hTlog,le_div_iff₀ hε] at hlog
    have hzo : z ≠ o := by
      intro he
      simp [he] at hzr
      linarith only [hr,hzr]
    linarith only [hPositive,hlog,hRad_le z hzr.le,hN z hzP hzo]
  let D : Set ℂ := {x | r < dist x o ∧ dist x o < R ∧ t < ‖F x‖}
  have hDopen : IsOpen D :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      ((isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
        (isOpen_lt continuous_const hCont.norm))
  have hDbound : Bornology.IsBounded D := isBounded_ball.subset fun _ hx => hx.2.1
  have hClose (x : ℂ) (hx : x ∈ closure D) :
      r ≤ dist x o ∧ dist x o ≤ R ∧ t ≤ ‖F x‖ := by
    let S : Set ℂ := {x | r ≤ dist x o ∧ dist x o ≤ R ∧ t ≤ ‖F x‖}
    have hSc : IsClosed S :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        ((isClosed_le (continuous_id.dist continuous_const) continuous_const).inter
          (isClosed_le continuous_const hCont.norm))
    apply closure_minimal (t := S) _ hSc hx
    intro w hw
    exact ⟨hw.1.le,hw.2.1.le,hw.2.2.le⟩
  have hOutside (x : ℂ) (hx : x ∈ closure D) : x ∉ P ∧ x ≠ o ∧ F x ≠ 0 := by
    obtain ⟨h1,h2,h3⟩ := hClose x hx
    have hne : F x ≠ 0 := norm_pos_iff.mp (ht.trans_le h3)
    refine ⟨fun hxP => hne (hF0 x hxP h2), ?_, hne⟩
    intro he
    rw [he,dist_self] at h1
    exact hr.not_ge h1
  let g (x : ℂ) := rad x + ε * B x - f x
  have hG (x : ℂ) (hx : x ∈ closure D) : HarmonicAt g x := by
    obtain ⟨hxP,hxo,hxF⟩ := hOutside x hx
    have hRadH : HarmonicAt rad x := by
      have he : rad = (m/L) • ((fun _ : ℂ => Real.log R) -
          (fun y => Real.log (dist y o))) := by
        ext y
        simp only [rad,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_mul_eq_mul_div,
          mul_div_assoc]
      rw [he]
      exact ((harmonicAt_const (Real.log R)).sub (harmonicAt_log_dist x o hxo)).const_smul
    have hBH : HarmonicAt (ε • B) x := ((hFF x).harmonicAt_log_norm hxF).const_smul
    exact (hRadH.add hBH).sub (hH x hxP hxo)
  have hFront (x : ℂ) (hx : x ∈ frontier D) : g x ≤ 0 := by
    have hxC := frontier_subset_closure hx
    obtain ⟨h1,h2,h3⟩ := hClose x hxC
    obtain ⟨hxP,hxo,hxF⟩ := hOutside x hxC
    have hn := hN x hxP hxo
    have hεB := mul_nonpos_of_nonneg_of_nonpos hε.le (hB x h2 hxF)
    have hxD : x ∉ D := (hDopen.frontier_eq ▸ hx).2
    by_cases hx1 : dist x o = r
    · have hRad : rad x = m := by
        simp only [rad,hx1,← show L = Real.log R - Real.log r from rfl,div_self hL.ne',mul_one]
      have hin := hInner x hxP hx1
      dsimp only [g]
      linarith only [hRad,hin,hεB]
    by_cases hx2 : dist x o = R
    · have hRad : rad x = 0 := by simp [rad,hx2]
      dsimp only [g]
      linarith only [hRad,hn,hεB]
    have hx3 : ‖F x‖ = t :=
      le_antisymm (le_of_not_gt fun h3' =>
        hxD ⟨lt_of_le_of_ne h1 (Ne.symm hx1),lt_of_le_of_ne h2 hx2,h3'⟩) h3
    have hLog : B x = -(m+1)/ε := by
      dsimp only [B]
      rw [hx3,hTlog]
    have hUpper : ε * B x = -(m+1) := by
      rw [hLog,mul_div_cancel₀ _ hε.ne']
    dsimp only [g]
    linarith only [hUpper,hRad_le x h1,hn]
  have hGle := WP.External.V5Classical.harmonic_weak_maximum D g 0 hDopen hDbound
    (fun x hx => hG x (subset_closure hx))
    (fun x hx => (hG x hx).1.continuousAt.continuousWithinAt)
    hFront z ⟨hzr,hzR,hzF⟩
  exact hPositive.not_ge hGle

/-- A positive harmonic field with a pole cannot exist on the plane
outside a closed discrete puncture set. -/
theorem no_nonnegative_harmonic_pole_on_punctured_plane
    (P : Set ℂ) (hPc : IsClosed P) (hPd : IsDiscrete P)
    (o : ℂ) (ho : o ∉ P) (f : ℂ → ℝ)
    (hH : ∀ x ∉ P, x ≠ o → HarmonicAt f x)
    (hN : ∀ x ∉ P, x ≠ o → 0 ≤ f x)
    (hPole : Tendsto f (𝓝[≠] o) atTop) : False := by
  have hSmall : ∀ᶠ z in 𝓝[≠] o, z ∉ P ∧ z ≠ o := by
    filter_upwards [nhdsWithin_le_nhds (hPc.isOpen_compl.mem_nhds ho),self_mem_nhdsWithin]
      with z hz hzo
    exact ⟨hz,hzo⟩
  obtain ⟨z,hzP,hzo⟩ := hSmall.exists
  let m := 2 * f z + 1
  have hm : 0 < m := by dsimp [m]; linarith only [hN z hzP hzo]
  have hd : 0 < dist z o := dist_pos.mpr hzo
  have hNear := hPole.eventually_gt_atTop m
  rw [eventually_nhdsWithin_iff] at hNear
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp hNear
  let r := min (a/2) (dist z o/2)
  have hr : 0 < r := lt_min (half_pos ha) (half_pos hd)
  have hzr : r < dist z o := (min_le_right _ _).trans_lt (half_lt_self hd)
  have hra : r < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hInner (x : ℂ) (_ : x ∉ P) (hx : dist x o = r) : m ≤ f x := by
    have hxo : x ≠ o := by
      intro h
      simp only [h,dist_self] at hx
      exact hr.ne' hx.symm
    exact (ha' (show x ∈ ball o a by rw [Metric.mem_ball,hx]; exact hra) hxo).le
  let R := Real.exp (2 * Real.log (dist z o) - Real.log r + 1)
  have hRlog : Real.log R = 2 * Real.log (dist z o) - Real.log r + 1 := Real.log_exp _
  have hRpos : 0 < R := Real.exp_pos _
  have hLogdz := Real.strictMonoOn_log hr hd hzr
  have hzR : dist z o < R := by
    apply (Real.strictMonoOn_log.lt_iff_lt hd hRpos).mp
    rw [hRlog]
    linarith only [hLogdz]
  have hL := harmonic_annulus_logarithmic_lower_bound P hPc hPd o f hH hN r R m hr
    (hzr.trans hzR) hm.le hInner z hzP hzr hzR
  have hHalf : 1/2 ≤ (Real.log R - Real.log (dist z o)) / (Real.log R - Real.log r) := by
    apply (le_div_iff₀ (sub_pos.mpr (Real.strictMonoOn_log hr hRpos (hzr.trans hzR)))).mpr
    rw [hRlog]
    linarith
  have hB := (mul_le_mul_of_nonneg_left hHalf hm.le).trans hL
  dsimp only [m] at hB
  linarith only [hB]

end WP.V5.Local.ConformalWitness.AnchoredHull
