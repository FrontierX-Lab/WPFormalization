import Papers.WP.Proof.HigherOrder.V5SourceModelTiltGrowth
import Math.Analysis.SlitDiskComparison

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.Analysis WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma source_centered_real_perturbation (F M : ℂ → ℂ) (x σ : ℝ) (k : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hxF : F x ≠ 0) (hxM : M x ≠ 0) (u : ℝ)
    (htM : M ((x*Real.exp (u/σ):ℝ):ℂ) ≠ 0)
    (he0 : ‖F x/M x-1‖ ≤ ε)
    (het : ‖F ((x*Real.exp (u/σ):ℝ):ℂ)/M ((x*Real.exp (u/σ):ℝ):ℂ)-1‖ ≤ ε) :
    ‖sourceCentered F x σ k u‖ ≤ 3*‖sourceCentered M x σ k u‖ ∧
    ‖sourceCentered F x σ k u-sourceCentered M x σ k u‖ ≤
      4*ε*‖sourceCentered M x σ k u‖ := by
  have he := source_centered_real_error_identity F M x σ k hxF hxM u htM
  have hb := normalized_relative_perturbation
    (F ((x*Real.exp (u/σ):ℝ):ℂ)/M ((x*Real.exp (u/σ):ℝ):ℂ)-1)
    (F x/M x-1) ε hε hεhalf het he0
  have he' : sourceCentered F x σ k u = sourceCentered M x σ k u*
      ((1+(F ((x*Real.exp (u/σ):ℝ):ℂ)/M ((x*Real.exp (u/σ):ℝ):ℂ)-1))/(1+(F x/M x-1))) := by
    rw [he]
    ring
  constructor
  · rw [he',norm_mul,mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left hb.1 (norm_nonneg _)
  · rw [he']
    have hid : ∀ a b : ℂ, a*b-a=a*(b-1) := by intros;ring
    rw [hid,norm_mul,mul_comm (4*ε)]
    exact mul_le_mul_of_nonneg_left hb.2 (norm_nonneg _)

lemma source_centered_true_and_real_growth (P : PsiTheory) (g p k : ℕ) (hp : 1 ≤ p)
    (hs : Stable g p) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ)
    (κ x σ r D ε : ℝ) (hD : 0 ≤ D) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hx : x ∈ Ioo (0:ℝ) xCritical)
    (htilt : ∀ w : ℂ, ‖w‖ ≤ r → x*Real.exp (w.re/σ) ∈ Ioo (0:ℝ) xCritical)
    (hreal : ∀ t ∈ Ico (0:ℝ) xCritical,
      sourceFiniteModel g p L S Bc Yc κ t ≠ 0 ∧ sourceMarkedFunction P g p t ≠ 0 ∧
      ‖sourceModelRelativeError P g p L S Bc Yc κ t‖ ≤ ε)
    (hMgrowth : ∀ w : ℂ, ‖w‖ ≤ r →
      ‖sourceCentered (sourceFiniteModel g p L S Bc Yc κ) x σ k w‖ ≤
        4*Real.exp (D*‖w‖^2+D*‖w‖)) :
    (∀ w : ℂ, ‖w‖ ≤ r →
      ‖sourceCentered (sourceMarkedFunction P g p) x σ k w‖ ≤
        12*Real.exp (D*‖w‖^2+D*‖w‖)) ∧
    (∀ u : ℝ, |u| ≤ r →
      sourceCentered (sourceMarkedFunction P g p) x σ k u =
        sourceCentered (sourceFiniteModel g p L S Bc Yc κ) x σ k u*
          (1+sourceModelRelativeError P g p L S Bc Yc κ (x*Real.exp (u/σ)))/
          (1+sourceModelRelativeError P g p L S Bc Yc κ x) ∧
      ‖sourceCentered (sourceMarkedFunction P g p) x σ k u-
        sourceCentered (sourceFiniteModel g p L S Bc Yc κ) x σ k u‖ ≤
          16*ε*Real.exp (D*u^2+D*|u|)) := by
  let F := sourceMarkedFunction P g p
  let M := sourceFiniteModel g p L S Bc Yc κ
  have hbase := hreal x ⟨hx.1.le,hx.2⟩
  have hcomp (u : ℝ) (hu : |u| ≤ r) :
      ‖sourceCentered F x σ k u‖ ≤ 3*‖sourceCentered M x σ k u‖ ∧
      ‖sourceCentered F x σ k u-sourceCentered M x σ k u‖ ≤ 4*ε*‖sourceCentered M x σ k u‖ := by
    have hn : ‖(u:ℂ)‖ ≤ r := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu
    have ht := htilt (u:ℂ) hn
    have htr := hreal (x*Real.exp (u/σ)) ⟨ht.1.le,ht.2⟩
    exact source_centered_real_perturbation F M x σ k ε hε hεhalf hbase.2.1 hbase.1 u
      htr.1 hbase.2.2 htr.2.2
  constructor
  · intro w hw
    have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have hcr := hcomp w.re (hre.trans hw)
    have hwr : ‖(w.re:ℂ)‖ ≤ r := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hre.trans hw
    have hwrnorm : ‖(w.re:ℂ)‖ ≤ ‖w‖ := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hre
    have he : D*‖(w.re:ℂ)‖^2+D*‖(w.re:ℂ)‖ ≤ D*‖w‖^2+D*‖w‖ := by
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwrnorm 2) hD)
        (mul_le_mul_of_nonneg_left hwrnorm hD)
    calc
      _ ≤ ‖sourceCentered F x σ k (w.re:ℂ)‖ :=
        source_centered_marked_domination P g p k hp hs x σ ⟨hx.1.le,hx.2⟩ w ⟨(htilt w hw).1.le,(htilt w hw).2⟩
      _ ≤ 3*(4*Real.exp (D*‖(w.re:ℂ)‖^2+D*‖(w.re:ℂ)‖)) :=
        hcr.1.trans (mul_le_mul_of_nonneg_left (hMgrowth _ hwr) (by norm_num))
      _ ≤ 12*Real.exp (D*‖w‖^2+D*‖w‖) := by
        convert mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num : (0:ℝ)≤12) using 1;ring
  · intro u hu
    have hn : ‖(u:ℂ)‖ ≤ r := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu
    have ht := htilt (u:ℂ) hn
    have htr := hreal (x*Real.exp (u/σ)) ⟨ht.1.le,ht.2⟩
    refine ⟨source_centered_real_error_identity F M x σ k hbase.2.1 hbase.1 u htr.1,?_⟩
    have hb := (hcomp u hu).2.trans (mul_le_mul_of_nonneg_left (hMgrowth _ hn) (by positivity : 0≤4*ε))
    calc
      _ ≤ 4*ε*(4*Real.exp (D*u^2+D*|u|)) := by
        simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hb
      _ = 16*ε*Real.exp (D*u^2+D*|u|) := by ring

end WP.HigherOrder.V5
