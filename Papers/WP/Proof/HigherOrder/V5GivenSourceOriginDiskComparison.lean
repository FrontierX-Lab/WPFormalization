import Papers.WP.Proof.HigherOrder.V5GivenSourceOriginGeometry
import Papers.WP.Proof.HigherOrder.V5OriginComparisonNumeric

set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.Analysis WP.Analysis.V5 WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma source_normalized_model_origin_bound (g p : ℕ) (hs : Stable g p)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ)
    (κ ρ Cs : ℝ) (_hρ : 0 < ρ) (hCs : 0 < Cs)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hUρ : Metric.closedBall (0:ℂ) ρ ⊆ U)
    (hlocal : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖S z‖ ≤ Cs*‖z‖ ∧ ‖Bc z‖ ≤ 2)
    (hP : ∀ z ∈ Ω, ‖finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ z‖ ≤ 2) :
    ∀ z : ℂ, ‖z‖ ≤ ρ →
      ‖sourceFiniteModel g p L S Bc Yc κ z/(markedModel g p 0/Real.pi:ℂ)‖ ≤
        (Cs+4)*Real.exp ((Cs+4)*(complexity g p:ℝ)*‖z‖) := by
  have hbase : (markedModel g p 0/Real.pi:ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_div] using Complex.ofReal_ne_zero.mpr
      (div_pos (markedModel_pos_parameter g p hs 0 ⟨le_rfl,y₀_pos⟩) Real.pi_pos).ne'
  intro z hz
  have hzU := hUρ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
  have hYΩ := (hsource.2.2.2.2.2.2.2.2.2.2.2.1 z hzU).1
  have hp := hP (Yc z) hYΩ
  have hl := hlocal z hz
  have hid : sourceFiniteModel g p L S Bc Yc κ z/(markedModel g p 0/Real.pi:ℂ) =
      Complex.exp (((complexity g p:ℝ):ℂ)*S z)*Bc z*
        finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ (Yc z) := by
    unfold sourceFiniteModel
    dsimp only
    field_simp [(div_ne_zero_iff.mp hbase).1]
  have he : ‖Complex.exp (((complexity g p:ℝ):ℂ)*S z)‖ ≤
      Real.exp ((Cs+4)*(complexity g p:ℝ)*‖z‖) := by
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply Real.exp_le_exp.mpr
    rw [norm_mul,Complex.norm_of_nonneg (Nat.cast_nonneg (complexity g p))]
    have hb := mul_le_mul_of_nonneg_left hl.1 (Nat.cast_nonneg (α := ℝ) (complexity g p))
    nlinarith [norm_nonneg z,Nat.cast_nonneg (α := ℝ) (complexity g p)]
  rw [hid,norm_mul,norm_mul]
  have hb := mul_le_mul (mul_le_mul he hl.2 (norm_nonneg _) (Real.exp_pos _).le) hp
    (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (by norm_num : (0:ℝ)≤2))
  nlinarith [Real.exp_pos ((Cs+4)*(complexity g p:ℝ)*‖z‖)]

/-- Same-source normalized origin comparison, with a single factorial-family
native bound and the already proved real optimal error as earlier inputs. -/
lemma given_source_origin_disk_comparison (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ)
    (κ ρ Cs Cr a0 d : ℝ) (hρ : 0 < ρ) (hρx : ρ < xCritical)
    (hCs : 0 < Cs) (hCr : 0 < Cr) (ha0 : 0 < a0)
    (hh1 : 1 ≤ (complexity g p:ℝ)) (hd : 0 < d)
    (hdρ : d ≤ ρ/18) (hda : 36*(Cs+4)*d ≤ a0)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hUρ : Metric.closedBall (0:ℂ) ρ ⊆ U)
    (hLa : ∀ j, AnalyticOnNhd ℂ (L j) Ω)
    (hlocal : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖S z‖ ≤ Cs*‖z‖ ∧ ‖Bc z‖ ≤ 2)
    (hP : ∀ z ∈ Ω, ‖finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ z‖ ≤ 2)
    (hreal : ∀ x ∈ Icc (0:ℝ) ρ,
      sourceFiniteModel g p L S Bc Yc κ x ≠ 0 ∧
      ‖sourceModelRelativeError P g p L S Bc Yc κ x‖ ≤ Cr*Real.exp (-a0*(complexity g p:ℝ))) :
    (∀ z : ℂ, ‖z‖ ≤ ρ →
      ‖(sourceMarkedFunction P g p z-sourceFiniteModel g p L S Bc Yc κ z)/(markedModel g p 0/Real.pi:ℂ)‖ ≤
        ((Cr+2)*(Cs+4))*Real.exp ((Cs+4)*(complexity g p:ℝ)*‖z‖)) ∧
    (∀ x ∈ Icc (0:ℝ) ρ,
      ‖(sourceMarkedFunction P g p x-sourceFiniteModel g p L S Bc Yc κ x)/(markedModel g p 0/Real.pi:ℂ)‖ ≤
        (Cr*(Cs+4))*Real.exp (-a0*(complexity g p:ℝ)+(Cs+4)*(complexity g p:ℝ)*x)) ∧
    (∀ z : ℂ, ‖z‖ ≤ d/4 →
      ‖(sourceMarkedFunction P g p z-sourceFiniteModel g p L S Bc Yc κ z)/(markedModel g p 0/Real.pi:ℂ)‖ ≤
        ((Cr+2)*(Cs+4))*Real.exp (-(a0/4)*(complexity g p:ℝ))) := by
  let h : ℝ := complexity g p
  let A : ℂ := (markedModel g p 0/Real.pi:ℂ)
  let Fn : ℂ → ℂ := fun z => sourceMarkedFunction P g p z/A
  let Mn : ℂ → ℂ := fun z => sourceFiniteModel g p L S Bc Yc κ z/A
  let D : ℝ := Cs+4
  have hD : 0 < D := by dsimp only [D];linarith
  have hA : A ≠ 0 := by
    simpa only [A,Complex.ofReal_div] using Complex.ofReal_ne_zero.mpr
      (div_pos (markedModel_pos_parameter g p hs 0 ⟨le_rfl,y₀_pos⟩) Real.pi_pos).ne'
  have hh : 0 < h := zero_lt_one.trans_le hh1
  have hMa : AnalyticOnNhd ℂ Mn (Metric.ball 0 ρ) :=
    (source_finite_model_holomorphic g p Ω U L S Bc Yc κ hsource hLa).div_const |>.mono
      (Metric.ball_subset_closedBall.trans hUρ)
  have hFa : AnalyticOnNhd ℂ Fn (Metric.ball 0 ρ) :=
    (marked_generating_analytic_disk P g p).div_const |>.mono (Metric.ball_subset_ball hρx.le)
  have hMb : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖Mn z‖ ≤ D*Real.exp (D*h*‖z‖) :=
    source_normalized_model_origin_bound g p hs Ω U L S Bc Yc κ ρ Cs hρ hCs hsource hUρ hlocal hP
  have hpos (z : ℂ) (hz : ‖z‖ ≤ ρ) : ‖Fn z‖ ≤ ‖Fn (‖z‖:ℂ)‖ := by
    have hx : ‖z‖ ∈ Ico (0:ℝ) xCritical := ⟨norm_nonneg z,hz.trans_lt hρx⟩
    have hdom := (marked_generating_disk_domination P g p hp hs ‖z‖ hx z le_rfl).trans_eq
      (marked_generating_norm_real P g p hp hs ‖z‖ hx).symm
    simpa only [Fn,sourceMarkedFunction,norm_div] using div_le_div_of_nonneg_right hdom (norm_nonneg A)
  have herr (x : ℝ) (hx : x ∈ Icc (0:ℝ) ρ) : Mn x ≠ 0 ∧ ‖Fn x/Mn x-1‖ ≤ Cr*Real.exp (-a0*h) := by
    refine ⟨div_ne_zero (hreal x hx).1 hA,?_⟩
    dsimp only [Fn,Mn]
    rw [div_div_div_cancel_right₀ hA]
    exact (hreal x hx).2
  have hdiff (x : ℝ) (hx : x ∈ Icc (0:ℝ) ρ) :
      ‖Fn x-Mn x‖ ≤ (Cr*Real.exp (-a0*h))*‖Mn x‖ := by
    have hid : Fn x-Mn x=Mn x*(Fn x/Mn x-1) := by field_simp [(herr x hx).1]
    rw [hid,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (herr x hx).2 (norm_nonneg _)
  have hexp : Real.exp (-a0*h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hFreal (x : ℝ) (hx : x ∈ Icc (0:ℝ) ρ) : ‖Fn x‖ ≤ (Cr+1)*‖Mn x‖ := by
    have hdif := hdiff x hx
    have ht := norm_sub_norm_le (Fn x) (Mn x)
    have he := mul_le_mul_of_nonneg_left hexp hCr.le
    nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg (Mn x))]
  have hnormdiff (z : ℂ) : (sourceMarkedFunction P g p z-sourceFiniteModel g p L S Bc Yc κ z)/A = Fn z-Mn z := by
    dsimp only [Fn,Mn];ring
  refine ⟨?_,?_,?_⟩
  · intro z hz
    rw [hnormdiff]
    have hr : ‖(‖z‖:ℂ)‖ ≤ ρ := by simpa only [Complex.norm_of_nonneg (norm_nonneg z)] using hz
    have hFn := (hpos z hz).trans ((hFreal ‖z‖ ⟨norm_nonneg z,hz⟩).trans
      (mul_le_mul_of_nonneg_left (hMb _ hr) (by linarith : 0≤Cr+1)))
    rw [Complex.norm_of_nonneg (norm_nonneg z)] at hFn
    have hMn := hMb z hz
    have ht := norm_sub_le (Fn z) (Mn z)
    dsimp only [D,h] at *
    nlinarith
  · intro x hx
    rw [hnormdiff]
    have hb := (hdiff x hx).trans (mul_le_mul_of_nonneg_left
      (hMb (x:ℂ) (by simpa only [Complex.norm_of_nonneg hx.1] using hx.2)) (by positivity : 0≤Cr*Real.exp (-a0*h)))
    rw [Complex.norm_of_nonneg hx.1] at hb
    have heq : (Cr*Real.exp (-a0*h))*(D*Real.exp (D*h*x))=Cr*D*Real.exp (-a0*h+D*h*x) := by rw [Real.exp_add];ring
    exact hb.trans_eq heq
  · intro z hz
    rw [hnormdiff]
    exact fixed_small_disk_comparison_gevrey_one Fn Mn ρ D Cr a0 d h hρ hD hCr ha0 hd hdρ hda hh1
      hFa hMa hMb hpos herr z hz

end WP.HigherOrder.V5
