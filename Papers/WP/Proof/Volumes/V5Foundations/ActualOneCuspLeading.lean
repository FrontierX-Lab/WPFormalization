import Papers.WP.Proof.Volumes.OriginNormalization
/-! Exact source PF17 from the actual first marked prefactor and the literal
origin normalization. No fixed-cusp/MZ universal-constant theorem is used. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsOneCuspProof
open Set

lemma leading_one_scale_error (g : ℕ) (hg : 2 ≤ g) :
    0 < leadingVolume g 1/fixedCuspLeadingScale g 1 ∧
    leadingVolume g 1/fixedCuspLeadingScale g 1 ≤ 2 ∧
    |leadingVolume g 1/fixedCuspLeadingScale g 1-1| ≤ 1/(g:ℝ) := by
  have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hgp : (0:ℝ) < g := by linarith
  have hden : 0 < 2*(g:ℝ)-1 := by linarith
  have hinv : 0 < 1/(2*(g:ℝ)-1) := by positivity
  have hcmp : 1/(2*(g:ℝ)-1) ≤ 1/(g:ℝ) :=
    div_le_div_of_nonneg_left zero_le_one hgp (by linarith)
  rw [leadingVolume_one_over_fixed_scale g hg]
  have hs := Real.sq_sqrt (show 0 ≤ 1+1/(2*(g:ℝ)-1) by positivity)
  have hp : 0 < Real.sqrt (1+1/(2*(g:ℝ)-1)) := Real.sqrt_pos.mpr (by positivity)
  have hs1 : 1 ≤ Real.sqrt (1+1/(2*(g:ℝ)-1)) :=
    (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+1/(2*(g:ℝ)-1) by linarith))
  refine ⟨hp,?_,?_⟩
  · have hi : 1/(g:ℝ) ≤ 1 := (div_le_one hgp).mpr (by linarith)
    nlinarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (1+1/(2*(g:ℝ)-1))-1)]
    nlinarith

theorem one_cusp_wp_leading_proved (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G,
      |volumeModel P g 1 /
        (Real.Gamma (2*(g:ℝ)-1)*(4*Real.pi^2)^(2*g-2)/Real.sqrt (Real.pi*g))-1| ≤
          C*Real.log ((g:ℝ)+1)/(g:ℝ) := by
  obtain ⟨C,hC,G,hbound⟩ := absolute_prefactor P 1 (by norm_num)
  refine ⟨2*C+1/Real.log 2,by positivity,max 2 G,by omega,?_⟩
  intro g hg
  have hg2 : 2 ≤ g := by omega
  have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg2
  have hgp : (0:ℝ) < g := by linarith
  have hs : Stable g 1 := by unfold Stable;omega
  have h0 : (0:ℝ) ∈ Ico 0 y₀ := ⟨le_rfl,y₀_pos⟩
  have hM := markedModel_pos_parameter g 1 hs 0 h0
  have hL : 0 < leadingVolume g 1 := by
    rw [←markedModel_one_zero_leading g (by omega)]
    positivity
  have hS : 0 < fixedCuspLeadingScale g 1 := by unfold fixedCuspLeadingScale;positivity
  have hB : |volumeModel P g 1/leadingVolume g 1-1| ≤ C*Real.log ((g:ℝ)+1)/(g:ℝ) := by
    rw [volume_one_over_leading P g hg2]
    simpa only [XR_zero] using hbound g (by omega) 0 h0
  obtain ⟨hq,hq2,hqe⟩ := leading_one_scale_error g hg2
  have hlog : Real.log 2 ≤ Real.log ((g:ℝ)+1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbudget : 1/(g:ℝ) ≤ (1/Real.log 2)*Real.log ((g:ℝ)+1)/(g:ℝ) := by
    apply div_le_div_of_nonneg_right _ hgp.le
    have h : (1:ℝ) ≤ Real.log ((g:ℝ)+1)/Real.log 2 :=
      (le_div_iff₀ hlog2).mpr (by simpa only [one_mul] using hlog)
    simpa only [div_eq_mul_inv,mul_comm,one_mul] using h
  rw [←fixedCuspLeadingScale_one_gamma g (by omega)]
  have he : volumeModel P g 1/fixedCuspLeadingScale g 1-1 =
      (leadingVolume g 1/fixedCuspLeadingScale g 1)*(volumeModel P g 1/leadingVolume g 1-1)+
        (leadingVolume g 1/fixedCuspLeadingScale g 1-1) := by
    field_simp [hL.ne',hS.ne']
    ring
  rw [he]
  calc _ ≤ |(leadingVolume g 1/fixedCuspLeadingScale g 1)*(volumeModel P g 1/leadingVolume g 1-1)|+
           |leadingVolume g 1/fixedCuspLeadingScale g 1-1| := abs_add_le _ _
       _ ≤ 2*(C*Real.log ((g:ℝ)+1)/(g:ℝ))+1/(g:ℝ) := by
         rw [abs_mul,abs_of_pos hq]
         exact add_le_add (mul_le_mul hq2 hB (abs_nonneg _) (by norm_num)) hqe
       _ ≤ 2*(C*Real.log ((g:ℝ)+1)/(g:ℝ))+(1/Real.log 2)*Real.log ((g:ℝ)+1)/(g:ℝ) :=
         by linarith [hbudget]
       _ = _ := by ring

end WP.V5.FoundationsOneCuspProof
