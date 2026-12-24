import Papers.WP.Proof.HigherOrder.V5SlitHarmonicComparison

/-! The two-constants principle with the exact limiting boundary data of
the original slit theorem. A weighted holomorphic maximum avoids taking
the logarithm of a possibly zero function. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set Filter Metric InnerProductSpace
open scoped Topology

namespace WP.HigherOrder.V5

open WP.V5.Task2.HigherOrder.Repr2

private theorem weighted_norm_locally_constant_at_max
    (D : Set ℂ) (hD : IsOpen D) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f D)
    (h : ℂ → ℝ) (hh : HarmonicOnNhd h D) (p : ℂ) (hp : p ∈ D)
    (hMax : IsLocalMax (fun z => ‖f z‖ * Real.exp (-h z)) p) :
    ∀ᶠ z in 𝓝 p, ‖f z‖ * Real.exp (-h z) = ‖f p‖ * Real.exp (-h p) := by
  obtain ⟨r, hr, hBD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hp)
  obtain ⟨F, hF, hRe⟩ := (hh.mono hBD).exists_analyticOnNhd_ball_re_eq
  let g (z : ℂ) := f z * Complex.exp (-F z)
  have hB : ∀ᶠ q in 𝓝 p, q ∈ ball p r := ball_mem_nhds p hr
  have hEq (q : ℂ) (hq : q ∈ ball p r) : ‖g q‖ = ‖f q‖ * Real.exp (-h q) := by
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, (show (F q).re = h q from hRe hq)]
  have hG : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ g q := hB.mono fun q hq =>
    (hf.differentiableAt (hD.mem_nhds (hBD hq))).mul
      (Complex.differentiable_exp.differentiableAt.comp q (hF q hq).differentiableAt.neg)
  have hNorm : IsLocalMax (norm ∘ g) p := by
    filter_upwards [hB, hMax] with q hq hle
    change ‖g q‖ ≤ ‖g p‖
    rw [hEq q hq, hEq p (mem_ball_self hr)]
    exact hle
  filter_upwards [hB, Complex.norm_eventually_eq_of_isLocalMax hG hNorm]
    with q hq hSame
  rwa [hEq q hq, hEq p (mem_ball_self hr)] at hSame

private theorem weighted_norm_le_one
    (D : Set ℂ) (hD : IsOpen D) (hBounded : Bornology.IsBounded D)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f D) (h : ℂ → ℝ) (hh : HarmonicOnNhd h D)
    (hBoundary : ∀ a ∈ frontier D, ∀ c : ℝ, 1 < c →
      ∀ᶠ z in 𝓝[D] a, ‖f z‖ * Real.exp (-h z) < c) :
    ∀ z ∈ D, ‖f z‖ * Real.exp (-h z) ≤ 1 := by
  let v z := ‖f z‖ * Real.exp (-h z)
  have hv : ContinuousOn v D := hf.continuousOn.norm.mul
    (Real.continuous_exp.comp_continuousOn hh.continuousOn.neg)
  intro x hx
  change v x ≤ 1
  by_contra! hX
  let c := (1 + v x) / 2
  have hc : 1 < c := by dsimp [c]; linarith
  have hxc : c ≤ v x := by dsimp [c]; linarith
  let S := D ∩ {z | c ≤ v z}
  have hxS : x ∈ S := ⟨hx, hxc⟩
  have hSClosed : IsClosed S := isClosed_of_closure_subset fun q hq => by
    by_cases hqD : q ∈ D
    · refine ⟨hqD, ?_⟩
      by_contra hqv
      have hqLow : v q < c := lt_of_not_ge hqv
      have hLow : {p | v p < c} ∈ 𝓝 q :=
        (hv.continuousAt (hD.mem_nhds hqD)).preimage_mem_nhds (isOpen_Iio.mem_nhds hqLow)
      obtain ⟨p, hpLow, hpS⟩ := mem_closure_iff_nhds.mp hq _ hLow
      exact (show v p < c from hpLow).not_ge hpS.2
    · exfalso
      have hqFront : q ∈ frontier D := hD.frontier_eq.symm ▸ ⟨closure_mono inter_subset_left hq, hqD⟩
      have hLow := hBoundary q hqFront c hc
      rw [eventually_nhdsWithin_iff] at hLow
      obtain ⟨p, hpLow, hpS⟩ := mem_closure_iff_nhds.mp hq _ hLow
      exact (hpLow hpS.1).not_ge hpS.2
  have hS : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSClosed
    (hBounded.subset inter_subset_left)
  obtain ⟨p, hp, hMax⟩ := hS.exists_isMaxOn ⟨x, hxS⟩ (hv.mono inter_subset_left)
  have hAll (w : ℂ) (hw : w ∈ D) : v w ≤ v p := by
    by_cases hle : c ≤ v w
    · exact hMax ⟨hw, hle⟩
    · exact (lt_of_not_ge hle).le.trans hp.2
  let M := S ∩ v ⁻¹' {v p}
  have hMp : p ∈ M := ⟨hp, rfl⟩
  have hMClosed : IsClosed M := (hv.mono inter_subset_left).preimage_isClosed_of_isClosed
    hSClosed isClosed_singleton
  have hMOpen : IsOpen M := isOpen_iff_mem_nhds.mpr fun q hq => by
    have hqD : q ∈ D := hq.1.1
    have hqEq : v q = v p := hq.2
    have hqMax : IsLocalMax v q := by
      filter_upwards [hD.mem_nhds hqD] with w hw
      exact (hAll w hw).trans_eq hqEq.symm
    filter_upwards [hD.mem_nhds hqD, weighted_norm_locally_constant_at_max D hD f hf h hh q hqD hqMax]
      with w hw hwEq
    have hvEq : v w = v p := hwEq.trans hqEq
    exact ⟨⟨hw, hp.2.trans_eq hvEq.symm⟩, hvEq⟩
  have hUniv : M = univ := (show IsClopen M from ⟨hMClosed, hMOpen⟩).eq_univ ⟨p, hMp⟩
  have hB := hBounded.subset (show M ⊆ D from inter_subset_left.trans inter_subset_left)
  rw [hUniv] at hB
  exact NormedSpace.unbounded_univ ℝ ℂ hB

private theorem strict_weighted_boundary_of_limBound
    (D : Set ℂ) (f : ℂ → ℂ) (h : ℂ → ℝ) (p : ℂ)
    (hc : ContinuousWithinAt h D p) (b : ℝ) (hb : 0 < b) (hValue : h p = Real.log b)
    (hLim : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[D] p, ‖f z‖ ≤ b + ε)
    (c : ℝ) (hc1 : 1 < c) : ∀ᶠ z in 𝓝[D] p, ‖f z‖ * Real.exp (-h z) < c := by
  let δ := b * (c - 1) / 2
  have hδ : 0 < δ := div_pos (mul_pos hb (sub_pos.mpr hc1)) (by norm_num)
  have hCont : ContinuousWithinAt (fun w => (b + δ) * Real.exp (-h w)) D p :=
    continuousWithinAt_const.mul (Real.continuous_exp.continuousAt.comp_continuousWithinAt hc.neg)
  have hLt : (b + δ) * Real.exp (-h p) < c := by
    rw [hValue, Real.exp_neg, Real.exp_log hb]
    have hExact : (b + δ) * b⁻¹ = (1 + c) / 2 := by
      dsimp only [δ]
      field_simp [hb.ne']
      ring
    rw [hExact]
    linarith
  have hWt : ∀ᶠ z in 𝓝[D] p, (b + δ) * Real.exp (-h z) < c :=
    hCont.eventually (isOpen_Iio.mem_nhds hLt)
  filter_upwards [hLim δ hδ, hWt] with w h₁ h₂
  exact (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_lt h₂

/-- The sharp original two-constants estimate with separate boundary
limsup bounds, for the same genuine Dirichlet weight. -/
theorem slit_two_constants_proved (R T b B α : ℝ) (hT : 0 < T) (hTR : T < R)
    (hb : 0 < b) (hbB : b ≤ B)
    (ω : ℂ → ℝ) (hω : SlitDirichletWeight R T ω)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (slitDisk R T))
    (hslit : ∀ a ∈ realSlit T, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ w in 𝓝[slitDisk R T] a, ‖f w‖ ≤ b + ε)
    (houter : ∀ a : ℂ, ‖a‖ = R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ w in 𝓝[slitDisk R T] a, ‖f w‖ ≤ B + ε)
    (z : ℂ) (hz : z ∈ slitDisk R T) (hα : α ≤ ω z) :
    ‖f z‖ ≤ Real.rpow b α * Real.rpow B (1 - α) := by
  let D := slitDisk R T
  let h (w : ℂ) := Real.log b * ω w + Real.log B * (1 - ω w)
  have hB : 0 < B := hb.trans_le hbB
  have hD : IsOpen D := isOpen_ball.sdiff (real_slit_isClosed T)
  have hBound : Bornology.IsBounded D := Metric.isBounded_ball.subset sdiff_subset
  have hH : HarmonicOnNhd h D := by
    intro w hw
    have hωw := hω.2.1 w hw
    exact (hωw.const_smul (c := Real.log b)).add
      (((harmonicAt_const (1 : ℝ)).sub hωw).const_smul (c := Real.log B))
  have hClosure : closure D ⊆ closedBall (0 : ℂ) R :=
    closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
  have hCont : ContinuousOn h (closure D) := by
    have hw := hω.1.mono hClosure
    exact (continuousOn_const.mul hw).add (continuousOn_const.mul (continuousOn_const.sub hw))
  have hBdy : ∀ p ∈ frontier D, ∀ c : ℝ, 1 < c →
      ∀ᶠ w in 𝓝[D] p, ‖f w‖ * Real.exp (-h w) < c := by
    intro p hp c hc
    have hpCl : p ∈ closure D := frontier_subset_closure hp
    have hcP : ContinuousWithinAt h D p := (hCont p hpCl).mono subset_closure
    by_cases hpSlit : p ∈ realSlit T
    · refine strict_weighted_boundary_of_limBound D f h p hcP b hb ?_ (hslit p hpSlit) c hc
      dsimp only [h]
      rw [hω.2.2.1 p hpSlit]
      ring
    · have hpOut : ‖p‖ = R := by
        have hle : ‖p‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hClosure hpCl
        refine le_antisymm hle (le_of_not_gt fun hlt => ?_)
        have hMem : p ∈ D := ⟨by simpa only [mem_ball, dist_zero_right] using hlt, hpSlit⟩
        rw [hD.frontier_eq] at hp
        exact hp.2 hMem
      refine strict_weighted_boundary_of_limBound D f h p hcP B hB ?_ (houter p hpOut) c hc
      dsimp only [h]
      rw [hω.2.2.2 p hpOut]
      ring
  have hW := weighted_norm_le_one D hD hBound f hf h hH hBdy z hz
  have hW' : ‖f z‖ ≤ Real.exp (h z) := by
    rw [Real.exp_neg, ← div_eq_mul_inv] at hW
    exact ((div_le_iff₀ (Real.exp_pos _)).mp hW).trans_eq (one_mul _)
  have hLog : Real.log b ≤ Real.log B := Real.log_le_log hb hbB
  have hSlope : h z ≤ Real.log b * α + Real.log B * (1 - α) := by
    dsimp only [h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hα) (sub_nonneg.mpr hLog)]
  calc
    ‖f z‖ ≤ Real.exp (h z) := hW'
    _ ≤ Real.exp (Real.log b * α + Real.log B * (1 - α)) := Real.exp_le_exp.mpr hSlope
    _ = Real.rpow b α * Real.rpow B (1 - α) := by
      change _ = b ^ α * B ^ (1 - α)
      rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hB, Real.exp_add]

end WP.HigherOrder.V5
