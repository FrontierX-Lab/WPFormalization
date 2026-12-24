import Papers.WP.Proof.Volumes.FirstCorrection.FirstCorrectionProved

/-! The unchanged AV5 statement, using the genuine v3 all-order unmarked
expansion and the independently computed exact first canonical coefficient.
No new asymptotic assumption or external declaration is introduced. -/
noncomputable section
namespace WP.V5.Stage1.FirstCoefficients
open WP WP.HigherOrder Filter
open scoped Topology

/-- AV5 with its original second-order remainder and a single genus threshold. -/
theorem unmarked_first_correction_proved (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |volumeModel P g 0/leadingVolume g 0-
        (1+(7/12-17/(6*Real.pi^2))/(g:ℝ))| ≤ C/(g:ℝ)^2 := by
  obtain ⟨C,B,c,N,hC,hB,hc,herr⟩ := unmarked_volume_gevrey_two_sequence P
  have hs := Analysis.complexity_real_tendsto_atTop 1
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp
    (hs.eventually (eventually_ge_atTop ((1/c)^2)))
  let a : ℝ := 7/6-17/(3*Real.pi^2)
  let D : ℝ := C*B^2*4
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D+|a|,by positivity,max 2 (max N N₁),le_max_left _ _,?_⟩
  intro g hg
  have hg2 : 2 ≤ g := (le_max_left _ _).trans hg
  have hgN : N ≤ g := ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have hgN₁ : N₁ ≤ g := ((le_max_right _ _).trans (le_max_right _ _)).trans hg
  have hgpos : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  let h : ℝ := complexity g 1
  have hh : 0 < h := (herr g hgN).1
  have hlarge : (1/c)^2 ≤ h := hN₁ g hgN₁
  have hwindow : (1 : ℝ) ≤ c*Real.sqrt h := by
    have ht := mul_le_mul_of_nonneg_left hlarge (sq_nonneg c)
    have he : c^2*(1/c)^2 = 1 := by field_simp
    rw [he] at ht
    have hsqrt := Real.sq_sqrt hh.le
    have hnonneg := mul_nonneg hc.le (Real.sqrt_nonneg h)
    nlinarith
  have he := (herr g hgN).2 1 (by simpa only [Nat.cast_one] using hwindow)
  change |volumeModel P g 0/leadingVolume g 0-
    Analysis.inversePowerTruncation (canonicalUnmarkedSeries P) 1 h| ≤ _ at he
  have hzero : PowerSeries.coeff 0 (canonicalUnmarkedSeries P) = 1 :=
    unmarkedCoefficient_zero P
  have hone : PowerSeries.coeff 1 (canonicalUnmarkedSeries P) = a :=
    unmarked_first_exact_proved P
  have herror : |volumeModel P g 0/leadingVolume g 0-(1+a/h)| ≤ D/h^2 := by
    simpa only [Analysis.inversePowerTruncation,Finset.sum_range_succ,
      Finset.sum_range_zero,zero_add,hzero,hone,pow_zero,div_one,pow_one,
      Nat.reduceAdd,Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,
      Nat.cast_one,Nat.cast_ofNat,mul_one,show (2:ℝ)^2 = 4 by norm_num,D,h] using he
  have hscale : h = 2*(g:ℝ)-1 := by
    dsimp [h,complexity]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hgh : (g:ℝ) ≤ h := by
    have : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
    linarith [hscale]
  have hden : (g:ℝ)^2 ≤ h^2 := by nlinarith
  have herror' : |volumeModel P g 0/leadingVolume g 0-(1+a/h)| ≤ D/(g:ℝ)^2 :=
    herror.trans (div_le_div_of_nonneg_left hD.le (sq_pos_of_pos hgpos) hden)
  have hshift : |a/h-a/(2*(g:ℝ))| ≤ |a|/(g:ℝ)^2 := by
    have heq : a/h-a/(2*(g:ℝ)) = a/(2*(g:ℝ)*h) := by
      rw [hscale]
      field_simp [hgpos.ne',show 2*(g:ℝ)-1 ≠ 0 by linarith [hscale]]
      ring
    rw [heq,abs_div,abs_of_pos (by positivity : 0 < 2*(g:ℝ)*h)]
    apply div_le_div_of_nonneg_left (abs_nonneg a) (sq_pos_of_pos hgpos)
    nlinarith
  have hconvert : (7/12-17/(6*Real.pi^2))/(g:ℝ) = a/(2*(g:ℝ)) := by
    dsimp [a]
    ring
  rw [hconvert]
  calc
    _ ≤ |volumeModel P g 0/leadingVolume g 0-(1+a/h)| +
        |(1+a/h)-(1+a/(2*(g:ℝ)))| := abs_sub_le _ _ _
    _ ≤ D/(g:ℝ)^2 + |a|/(g:ℝ)^2 := by
      exact add_le_add herror' (by simpa only [add_sub_add_left_eq_sub] using hshift)
    _ = (D+|a|)/(g:ℝ)^2 := by ring

end WP.V5.Stage1.FirstCoefficients
