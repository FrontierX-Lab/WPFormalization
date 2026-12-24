import Papers.WP.Proof.Volumes.VolumeRatiosGenus
import Papers.WP.Proof.Volumes.IndependentCuspRatios

/-! The original QL6 illustration from the proved actual coefficient-ratio
estimates at their original common saddle. No cusp cap or new remainder
hypothesis is introduced. A fixed positive power kappa=1 suffices. -/
noncomputable section
namespace WP.V5.Stage1.EasyNumerical
open WP Set

private lemma rescale_cusp_error (g h a C : ℝ) (hg : 0 < g) (hh : 0 < h)
    (hgh : g ≤ h) (hscale : h = 2*g-1) (hC : 0 ≤ C)
    (herr : |a-1| ≤ C/g) :
    |a*(2*g/h)-1| ≤ (2*C+1)/g := by
  have hs : |2*g/h| ≤ 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*g/h)]
    exact (div_le_iff₀ hh).mpr (by linarith)
  have hsminus : 2*g/h-1 = 1/h := by
    apply (eq_div_iff hh.ne').mpr
    field_simp
    linarith
  have hshift : |2*g/h-1| ≤ 1/g := by
    rw [hsminus,abs_of_nonneg (by positivity : 0 ≤ 1/h)]
    exact div_le_div_of_nonneg_left zero_le_one hg hgh
  calc
    _ = |(a-1)*(2*g/h)+(2*g/h-1)| := by congr 1; ring
    _ ≤ |a-1| * |2*g/h| + |2*g/h-1| := by
      simpa only [abs_mul] using abs_add_le ((a-1)*(2*g/h)) (2*g/h-1)
    _ ≤ (C/g)*2+1/g := add_le_add
      (mul_le_mul herr hs (abs_nonneg _) (by positivity)) hshift
    _ = _ := by ring

theorem volume_ratio_power_illustration_proved (P : PsiTheory) :
    ∃ κ C H : ℝ, 0 < κ ∧ 0 < C ∧ 0 < H ∧
    ∀ g n : ℕ, 2 ≤ g → 2 ≤ n →
      let h : ℝ := 2*(g:ℝ)-1
      let k : ℝ := n-1
      let M := min h k
      let Y := densityY (2*k/h)
      H ≤ M →
        |(volumeModel P g n/volumeModel P (g-1) (n+2))/(Real.pi^2/(2*r Y))-1| ≤
          C*Real.rpow M (-κ) ∧
        |(volumeModel P g (n+1)/(2*(g:ℝ)*volumeModel P g n))/
          (Real.pi^2*k/((g:ℝ)*XR Y))-1| ≤ C*Real.rpow M (-κ) := by
  obtain ⟨B,hB,GB,hb⟩ := volume_ratios_genus_at_extraction_density P
  obtain ⟨C,hC,GC,hc⟩ := volume_ratios_cusp_at_extraction_density_of_model_bound_independent P
    Analysis.ratioQ_cusp_uniform_rate
  let A : ℝ := B+2*C+1
  let G : ℕ := max 2 (max GB GC)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨1,2*A,2*(G:ℝ)+2,by norm_num,by positivity,by positivity,?_⟩
  intro g n hg hn h k M Y hlarge
  have hgpos : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have hh : 0 < h := by dsimp [h]; linarith
  have hk : 0 < k := by
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    dsimp [k]; linarith
  have hgh : (g:ℝ) ≤ h := by dsimp [h]; linarith
  have hMpos : 0 < M := lt_min hh hk
  have hMh : M ≤ h := min_le_left _ _
  have hM2g : M ≤ 2*(g:ℝ) := by dsimp [h] at hMh; linarith
  have hGgR : (G:ℝ) ≤ g := by dsimp [h] at hMh; linarith
  have hGg : G ≤ g := by exact_mod_cast hGgR
  have hgB : GB ≤ g := (le_max_left _ _).trans ((le_max_right _ _).trans hGg)
  have hgC : GC ≤ g := (le_max_right _ _).trans ((le_max_right _ _).trans hGg)
  have hcomplex : (complexity g 1:ℝ) = h := by
    dsimp [h,complexity]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hknat : ((n-1:ℕ):ℝ) = k := by
    dsimp [k]
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hY : Y ∈ Ico (0:ℝ) y₀ := (Analysis.densityY_spec (2*k/h) (by positivity)).1
  have hBprofile : profileB (2*k/h) = Real.pi^2/(2*r Y) :=
    Analysis.volume_profile_B_physical _ (by positivity)
  have hCprofile : profileC (2*k/h) = (2*k/h)*Real.pi^2/XR Y := by
    rw [profileC,ite_eq_right (ne_of_gt (by positivity : 0 < 2*k/h))]
  have hx : 0 < XR Y := by
    have hd := (Analysis.densityY_spec (2*k/h) (by positivity)).2
    have hYpos : 0 < Y := by
      by_contra hnot
      have hz : Y = 0 := le_antisymm (le_of_not_gt hnot) hY.1
      change density Y = 2*k/h at hd
      rw [hz,density_zero_value] at hd
      have : 0 < 2*k/h := by positivity
      linarith
    simpa only [XR_zero] using XR_strictMonoOn y₀_pos.le hY.2.le hYpos
  have hberror : |(volumeModel P g n/volumeModel P (g-1) (n+2))/
      (Real.pi^2/(2*r Y))-1| ≤ B/(g:ℝ) := by
    have he := hb g hgB n (by omega)
    simpa only [hcomplex,hknat,hBprofile] using he
  have hcerror : |(volumeModel P g (n+1)/(2*(g:ℝ)*volumeModel P g n))/
      profileC (2*k/h)-1| ≤ C/(g:ℝ) := by
    simpa only [hcomplex,hknat] using hc g hgC n (by omega)
  have hnormalize (v : ℝ) : v/(Real.pi^2*k/((g:ℝ)*XR Y)) =
      (v/profileC (2*k/h))*(2*(g:ℝ)/h) := by
    rw [hCprofile]
    field_simp [Real.pi_ne_zero,hk.ne',hh.ne',hgpos.ne',hx.ne']
  have hcexact : |(volumeModel P g (n+1)/(2*(g:ℝ)*volumeModel P g n))/
      (Real.pi^2*k/((g:ℝ)*XR Y))-1| ≤ (2*C+1)/(g:ℝ) := by
    rw [hnormalize]
    exact rescale_cusp_error (g:ℝ) h _ C hgpos hh hgh rfl hC.le hcerror
  have hfinal : A/(g:ℝ) ≤ (2*A)*Real.rpow M (-(1:ℝ)) := by
    rw [Real.rpow_eq_pow,Real.rpow_neg_one,←div_eq_mul_inv]
    apply (div_le_div_iff₀ hgpos hMpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hM2g hA.le]
  constructor
  · exact hberror.trans ((div_le_div_of_nonneg_right
      (by dsimp [A]; linarith : B ≤ A) hgpos.le).trans hfinal)
  · exact hcexact.trans ((div_le_div_of_nonneg_right
      (by dsimp [A]; linarith : 2*C+1 ≤ A) hgpos.le).trans hfinal)

end WP.V5.Stage1.EasyNumerical
