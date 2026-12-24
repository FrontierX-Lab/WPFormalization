import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.CoefficientModel
import Papers.WP.Proof.Coefficients.AdjacentEndpointProof

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open Set Filter Asymptotics WP.External WP.Task2.CoefficientsWindows WP.Coefficients
open scoped _root_.Topology

lemma codimension_density_limit (ks : ℕ→ℕ) (α : ℝ)
    (hk : ∀ᶠ g in atTop,ks g<3*g-2)
    (hlim : Tendsto (fun g : ℕ => (ks g:ℝ)/g) atTop (𝓝 α)) :
    Tendsto (fun g : ℕ => ((3*g-2-ks g:ℕ):ℝ)/g) atTop (𝓝 (3-α)) := by
  have hh := ((tendsto_const_nhds (x:=(3:ℝ))).sub hlim).sub
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards [hk,eventually_ge_atTop (1:ℕ)] with g hkg hg
  have hgn : (g:ℝ)≠0 := by exact_mod_cast (show g≠0 by omega)
  have hn : 3*g-2-ks g+ks g+2=3*g := by omega
  have hr : ((3*g-2-ks g:ℕ):ℝ)+(ks g:ℝ)+2=3*(g:ℝ) := by exact_mod_cast hn
  field_simp
  nlinarith

theorem interior_boundary_ratio_limit_proof (P : PsiTheory) (ks : ℕ → ℕ) (α : ℝ)
    (hα : α∈Ioo 0 3) (hk : ∀ᶠ g in atTop, ks g<3*g-2)
    (hlim : Tendsto (fun g : ℕ => (ks g : ℝ)/g) atTop (𝓝 α)) :
    Tendsto (fun g : ℕ => boundaryA P g (ks g)/boundaryA P g (ks g+1))
      atTop (𝓝 (2*Real.pi^2/saddleZeta ((3-α)/2))) := by
  have hnum := codimension_density_limit ks α hk hlim
  have hν : Tendsto (fun g : ℕ => ((3*g-2-ks g:ℕ):ℝ)/(complexity g 1:ℝ))
      atTop (𝓝 ((3-α)/2)) := by
    have hh := hnum.div complexity_one_div_genus_tendsto (by norm_num : (2:ℝ)≠0)
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    have hgn : (g:ℝ)≠0 := by exact_mod_cast (show g≠0 by omega)
    change (((3*g-2-ks g:ℕ):ℝ)/g)/((complexity g 1:ℝ)/g)=_
    field_simp
  have hu : (3-α)/2∈Ioo (0:ℝ) (3/2) := by constructor <;>linarith [hα.1,hα.2]
  have hζ := (saddleZeta_hasDerivAt _ hu).continuousAt.tendsto.comp hν
  have ht : Tendsto (fun g : ℕ => (trigSaddle g (ks g))^2/2) atTop
      (𝓝 (saddleZeta ((3-α)/2))) := by
    apply hζ.congr'
    filter_upwards [hk,eventually_ge_atTop (1:ℕ)] with g hkg hg
    exact (trigSaddle_square_saddleZeta g (ks g) hg hkg).symm
  have hz := saddleZeta_pos ((3-α)/2) hu.1 hu.2.le
  have hh := ((adjacent_calibration_tendsto P ks hk).const_mul (2*Real.pi^2)).div ht hz.ne'
  simp only [mul_one] at hh
  apply hh.congr'
  filter_upwards [hk,eventually_ge_atTop (1:ℕ)] with g hkg hg
  have htp : trigSaddle g (ks g)≠0 := (trig_saddle_spec g (ks g) hg hkg).1.1.ne'
  rw [boundaryA_adjacent_eq_four_bracketAdjacentRatio]
  change (2*Real.pi^2*(bracketAdjacentRatio P g (ks g)*(trigSaddle g (ks g))^2/Real.pi^2))/((trigSaddle g (ks g))^2/2)=_
  field_simp
  ring

theorem interior_mixed_ratio_limit_proof (P : PsiTheory) (ks : ℕ → ℕ) (α : ℝ)
    (hα : α∈Ioo 0 3) (hk : ∀ᶠ g in atTop, ks g<3*g-2)
    (hlim : Tendsto (fun g : ℕ => (ks g : ℝ)/g) atTop (𝓝 α)) :
    Tendsto (fun g : ℕ => mixedJ P g (ks g) / ((g : ℝ)^2*mixedJ P g (ks g+1)))
      atTop (𝓝 (2*α*(3-α)/saddleZeta ((3-α)/2))) := by
  have hb := interior_boundary_ratio_limit_proof P ks α hα hk hlim
  have hm := codimension_density_limit ks α hk hlim
  have h2 : Tendsto (fun g : ℕ => (2*(ks g:ℝ)+3)/g) atTop (𝓝 (2*α)) := by
    have hh := (hlim.const_mul 2).add (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ))
    simp only [add_zero] at hh
    apply hh.congr
    intro g
    ring
  have hh := ((hb.mul h2).mul hm).div_const (2*Real.pi^2)
  have he : (2*Real.pi^2/saddleZeta ((3-α)/2)*(2*α)*(3-α))/(2*Real.pi^2)=
      2*α*(3-α)/saddleZeta ((3-α)/2) := by field_simp
  rw [he] at hh
  apply hh.congr'
  filter_upwards [hk,eventually_ge_atTop (1:ℕ)] with g hkg hg
  have hgn : (g:ℝ)≠0 := by exact_mod_cast (show g≠0 by omega)
  have hmgn : ((3*g-2-ks g:ℕ):ℝ)≠0 := by exact_mod_cast (show 3*g-2-ks g≠0 by omega)
  rw [coefficient_adjacent_dictionary_proof P g (ks g) hg hkg]
  field_simp

theorem top_positive_codimension_limits_proof (P : PsiTheory) (ms : ℕ → ℕ)
    (hm : ∀ᶠ g in atTop, 1 ≤ ms g ∧ ms g ≤ 3*g-2)
    (hlim : Tendsto (fun g : ℕ => (ms g : ℝ)/g) atTop (𝓝 0)) :
    Tendsto (fun g : ℕ => mixedJ P g (3*g-2-ms g) /
      ((g : ℝ)^2*mixedJ P g (3*g-2-ms g+1))) atTop (𝓝 (12/5)) ∧
    Tendsto (fun g : ℕ =>
      (boundaryA P g (3*g-2-ms g)/boundaryA P g (3*g-2-ms g+1)) /
        (4*Real.pi^2*(g : ℝ)/(5*ms g))) atTop (𝓝 1) := by
  have hb := adjacent_positive_codimension_endpoint P ms hm hlim
  have h6 : Tendsto (fun g : ℕ => (2*((3*g-2-ms g:ℕ):ℝ)+3)/g) atTop (𝓝 (6:ℝ)) := by
    have hh := (tendsto_const_nhds (x:=(6:ℝ))).sub
      ((hlim.const_mul 2).add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)))
    norm_num only [mul_zero,add_zero,sub_zero] at hh
    apply hh.congr'
    filter_upwards [hm,eventually_ge_atTop (1:ℕ)] with g hmg hg
    have hgn : (g:ℝ)≠0 := by exact_mod_cast (show g≠0 by omega)
    have hn : 3*g-2-ms g+ms g+2=3*g := by omega
    have hr : ((3*g-2-ms g:ℕ):ℝ)+(ms g:ℝ)+2=3*(g:ℝ) := by exact_mod_cast hn
    field_simp
    nlinarith
  refine ⟨?_,hb⟩
  have hh := (hb.mul h6).const_mul (2/5:ℝ)
  norm_num only [one_mul,show (2/5:ℝ)*6=12/5 by norm_num] at hh
  apply hh.congr'
  filter_upwards [hm,eventually_ge_atTop (1:ℕ)] with g hmg hg
  have hkg : 3*g-2-ms g<3*g-2 := by omega
  have hgn : (g:ℝ)≠0 := by exact_mod_cast (show g≠0 by omega)
  have hmn : (ms g:ℝ)≠0 := by exact_mod_cast (show ms g≠0 by omega)
  have hmc : 3*g-2-(3*g-2-ms g)=ms g := by omega
  rw [coefficient_adjacent_dictionary_proof P g (3*g-2-ms g) hg hkg,hmc]
  field_simp
  ring

end WP.V5.CoefficientsVolume
