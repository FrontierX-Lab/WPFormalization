import Papers.WP.Proof.Volumes.FirstCorrection.ActualSecondOrderSequences
import Papers.WP.Proof.Volumes.RatioModelIdentities
import Papers.WP.Proof.Marked.VolumeRatios

/-! Exact multiplicative finite shifts of the actual marked relative volume.
Both the true W ratios and the prescribed Gamma/square-root model remain visible. -/
noncomputable section
namespace WP.HigherOrder

lemma actualMarkedRatio_cusp (P : PsiTheory) (g p : ℕ) (hp : 1≤p)
    (hs : Stable g p) :
    actualMarkedRatio P g p = cuspCorrection P g p 0 *
      Real.sqrt ((complexity g p:ℝ)/(complexity g (p+1):ℝ)) *
        actualMarkedRatio P g (p+1) := by
  have hY : (0:ℝ)∈Set.Ico 0 y₀ := ⟨le_rfl,y₀_pos⟩
  have hYc : (0:ℝ)∈Set.Icc 0 y₀ := ⟨le_rfl,y₀_pos.le⟩
  have hs' : Stable g (p+1) := by unfold Stable at *; omega
  have hc : complexity g (p+1)=complexity g p+1 := by unfold complexity Stable at *; omega
  have hm : dimension g (p+1)=dimension g p+1 := by unfold dimension Stable at *; omega
  have hh : (0:ℝ)<complexity g p := by
    exact_mod_cast (show 0<complexity g p by unfold complexity Stable at *; omega)
  have hhn : (0:ℝ)<complexity g p+1 := by positivity
  have hM := (markedModel_pos_parameter g p hs 0 hY).ne'
  have hF := (markedF_pos_parameter P g (p+1) (by omega) hs' 0 hY).ne'
  rw [XR_zero] at hF
  have ha := (a_pos 0 hY).ne'
  have hr := (r_pos 0 hY).ne'
  have hA := (Analysis.marked_A_pos 0 hYc).ne'
  have hroot : Real.sqrt ((complexity g p:ℝ)/((complexity g p:ℝ)+1))≠0 :=
    (Real.sqrt_pos.mpr (div_pos hh hhn)).ne'
  unfold actualMarkedRatio cuspCorrection
  rw [W_eq_markedF_of_shift_flow P (string_flow_proof P) g p hs 0 hY,
    W_eq_markedF_of_shift_flow P (string_flow_proof P) g (p+1) hs' 0 hY,
    Analysis.ratioModel_cusp_identity g p hs 0 hY, hc, hm]
  simp only [XR_zero,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

lemma actualMarkedRatio_genus (P : PsiTheory) (g p : ℕ) (hg : 2≤g) (hp : 1≤p) :
    actualMarkedRatio P (g-1) (p+2) =
      genusCorrection P g p 0 * actualMarkedRatio P g p := by
  have hY : (0:ℝ)∈Set.Ico 0 y₀ := ⟨le_rfl,y₀_pos⟩
  have hs : Stable g p := by unfold Stable; omega
  have hW := W_pos P g p hp hs 0 ⟨le_rfl,y₀_pos.le⟩
  have hM := (markedModel_pos_parameter g p hs 0 hY).ne'
  have hF := (markedF_pos_parameter P g p hp hs 0 hY).ne'
  rw [XR_zero] at hF
  have hr := (r_pos 0 hY).ne'
  have he := markedF_genus_ratio_of_shift_flow P (string_flow_proof P) g p hg 0 hY hW
  rw [XR_zero] at he
  rw [genusCorrection_of_pos P g p 0 (by omega)]
  calc
    actualMarkedRatio P (g-1) (p+2) =
        (markedF P (g-1) (p+2) 0/(4*r 0*markedF P g p 0))*actualMarkedRatio P g p := by
      unfold actualMarkedRatio
      rw [Analysis.ratioModel_genus_identity g p hg 0 hY]
      field_simp
    _ = _ := by rw [he]

lemma actualMarkedRatio_same_cusps_shift (P : PsiTheory) (g p : ℕ)
    (hg : 3≤g) (hp : 1≤p) :
    actualMarkedRatio P (g-1) p = actualMarkedRatio P g p *
      (genusCorrection P g p 0 * cuspCorrection P (g-1) p 0 *
        cuspCorrection P (g-1) (p+1) 0 *
          Real.sqrt (1-2/(complexity g p:ℝ))) := by
  have hs : Stable (g-1) p := by unfold Stable; omega
  have hs' : Stable (g-1) (p+1) := by unfold Stable; omega
  have hc₀ : complexity (g-1) p+2=complexity g p := by unfold complexity; omega
  have hc₁ : complexity (g-1) (p+1)+1=complexity g p := by unfold complexity; omega
  have hc₂ : complexity (g-1) (p+2)=complexity g p := by unfold complexity; omega
  have hd₀ : (complexity (g-1) p:ℝ)=(complexity g p:ℝ)-2 := by
    have he := congrArg (fun n:ℕ => (n:ℝ)) hc₀
    push_cast at he
    linarith
  have hd₁ : (complexity (g-1) (p+1):ℝ)=(complexity g p:ℝ)-1 := by
    have he := congrArg (fun n:ℕ => (n:ℝ)) hc₁
    push_cast at he
    linarith
  have hh : (2:ℝ)<complexity g p := by
    exact_mod_cast (show 2<complexity g p by unfold complexity; omega)
  have hsqrt :
      Real.sqrt ((complexity (g-1) p:ℝ)/(complexity (g-1) (p+1):ℝ))*
        Real.sqrt ((complexity (g-1) (p+1):ℝ)/(complexity (g-1) (p+2):ℝ)) =
          Real.sqrt (1-2/(complexity g p:ℝ)) := by
    have hnonneg : 0≤((complexity g p:ℝ)-2)/((complexity g p:ℝ)-1) :=
      div_nonneg (by linarith) (by linarith)
    rw [hd₀,hd₁,hc₂,←Real.sqrt_mul hnonneg]
    congr 1
    have h₁ : (complexity g p:ℝ)-1≠0 := by linarith
    have h₀ : (complexity g p:ℝ)≠0 := by linarith
    field_simp
  rw [actualMarkedRatio_cusp P (g-1) p hp hs,
    actualMarkedRatio_cusp P (g-1) (p+1) (by omega) hs',
    show p+1+1=p+2 by omega, actualMarkedRatio_genus P g p (by omega) hp]
  calc
    _ = actualMarkedRatio P g p *
        (genusCorrection P g p 0 * cuspCorrection P (g-1) p 0 *
          cuspCorrection P (g-1) (p+1) 0 *
            (Real.sqrt ((complexity (g-1) p:ℝ)/(complexity (g-1) (p+1):ℝ))*
              Real.sqrt ((complexity (g-1) (p+1):ℝ)/(complexity (g-1) (p+2):ℝ)))) := by ring
    _ = _ := by rw [hsqrt]

end WP.HigherOrder
