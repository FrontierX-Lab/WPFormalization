import Papers.WP.Proof.Volumes.FirstCorrection.ActualMarkedShift

/-! The first marked coefficient is determined by the true finite genus
difference. The unknown second marked coefficient cancels. -/
noncomputable section
namespace WP.HigherOrder
open Filter
open scoped Topology

lemma markedCoefficient_next_first (P : PsiTheory) (p : ℕ) (hp : 1≤p) :
    markedCoefficient P (p+1) 1 0-markedCoefficient P p 1 0 =
      1/2-cuspCoefficient P 0 p 1 := by
  let h : ℕ→ℝ := fun g => complexity g p
  have hs : Tendsto h atTop atTop := Analysis.complexity_real_tendsto_atTop p
  have hN : Analysis.SecondOrderSequence (fun g => h g-(-1))
      (fun g => actualMarkedRatio P g (p+1)) (markedCoefficient P (p+1) 1 0)
        (markedCoefficient P (p+1) 2 0) := by
    apply (actualMarkedRatio_secondOrder P (p+1) (by omega)).congr'
    filter_upwards [eventually_ge_atTop 2] with g hg
    have hc : complexity g (p+1)=complexity g p+1 := by unfold complexity; omega
    simp only [hc,Nat.cast_add,Nat.cast_one,sub_neg_eq_add,h]
  have hNs := hN.shift hs
  have hC := actualCusp_secondOrder P p hp
  have hr := Analysis.sqrt_scale_ratio_limits hs
  have hprod := Analysis.first_scaled_limit_mul
    (Analysis.first_scaled_limit_mul (hC.first_limit hs) hr.2 hr.1)
    (hNs.first_limit hs) (hNs.tendsto hs)
  have hleft := (actualMarkedRatio_secondOrder P p hp).first_limit hs
  have hright : Tendsto (fun g => h g*(actualMarkedRatio P g p-1)) atTop
      (𝓝 (cuspCoefficient P 0 p 1+(-1/2)+markedCoefficient P (p+1) 1 0)) := by
    apply hprod.congr'
    filter_upwards [eventually_ge_atTop 2] with g hg
    have hs' : Stable g p := by unfold Stable; omega
    have hc : complexity g (p+1)=complexity g p+1 := by unfold complexity; omega
    rw [actualMarkedRatio_cusp P g p hp hs',hc]
    simp only [Nat.cast_add,Nat.cast_one,h]
  have he := tendsto_nhds_unique hleft hright
  linarith

lemma markedCoefficient_one_scalar_identity (P : PsiTheory) (p : ℕ) (hp : 1≤p) :
    2*markedCoefficient P p 1 0 =
      genusCoefficient P 0 p 2+cuspCoefficient P 0 p 2+2*cuspCoefficient P 0 p 1+
        genusCoefficient P 0 p 1*cuspCoefficient P 0 p 1+
        cuspCoefficient P 0 (p+1) 2+cuspCoefficient P 0 (p+1) 1+
        (genusCoefficient P 0 p 1+cuspCoefficient P 0 p 1)*cuspCoefficient P 0 (p+1) 1-
        1/2-(genusCoefficient P 0 p 1+cuspCoefficient P 0 p 1+
          cuspCoefficient P 0 (p+1) 1) := by
  let h : ℕ→ℝ := fun g => complexity g p
  have hs : Tendsto h atTop atTop := Analysis.complexity_real_tendsto_atTop p
  have hscale : ∀ᶠ g in atTop, (complexity (g-1) p:ℝ)=h g-2 := by
    filter_upwards [eventually_ge_atTop 3] with g hg
    have he : complexity (g-1) p+2=complexity g p := by unfold complexity; omega
    have ht := congrArg (fun n:ℕ => (n:ℝ)) he
    push_cast at ht
    dsimp[h]
    linarith
  have hscaleNext : ∀ᶠ g in atTop, (complexity (g-1) (p+1):ℝ)=h g-1 := by
    filter_upwards [eventually_ge_atTop 3] with g hg
    have he : complexity (g-1) (p+1)+1=complexity g p := by unfold complexity; omega
    have ht := congrArg (fun n:ℕ => (n:ℝ)) he
    push_cast at ht
    dsimp[h]
    linarith
  have hC : Analysis.SecondOrderSequence (fun g => h g-2)
      (fun g => cuspCorrection P (g-1) p 0) (cuspCoefficient P 0 p 1)
        (cuspCoefficient P 0 p 2) := by
    have ht := (actualCusp_secondOrder P p hp).comp (tendsto_sub_atTop_nat 1)
    apply ht.congr'
    filter_upwards [hscale] with g hg
    simp only [Function.comp_def,hg]
  have hN : Analysis.SecondOrderSequence (fun g => h g-1)
      (fun g => cuspCorrection P (g-1) (p+1) 0) (cuspCoefficient P 0 (p+1) 1)
        (cuspCoefficient P 0 (p+1) 2) := by
    have ht := (actualCusp_secondOrder P (p+1) (by omega)).comp (tendsto_sub_atTop_nat 1)
    apply ht.congr'
    filter_upwards [hscaleNext] with g hg
    simp only [Function.comp_def,hg]
  have hG := actualGenus_secondOrder P p hp
  have hR := Analysis.secondOrderSequence_sqrt_one_sub_two hs
  have hD := (((hG.mul hs (hC.shift hs)).mul hs (hN.shift hs)).mul hs hR)
  have heq : ∀ᶠ g in atTop, actualMarkedRatio P (g-1) p=actualMarkedRatio P g p*
      (genusCorrection P g p 0*cuspCorrection P (g-1) p 0*
        cuspCorrection P (g-1) (p+1) 0*Real.sqrt (1-2/h g)) := by
    filter_upwards [eventually_ge_atTop 3] with g hg
    exact actualMarkedRatio_same_cusps_shift P g p hg hp
  have hid := Analysis.first_coefficient_of_shift_product hs (tendsto_sub_atTop_nat 1)
    (actualMarkedRatio_secondOrder P p hp) hD hscale heq
  linear_combination -hid.2

end WP.HigherOrder
