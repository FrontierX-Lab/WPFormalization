import Papers.WP.Proof.Spectral.Huang.Adapters.ProvedRawCount
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalCountArithmetic

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral
open WP.External Real MeasureTheory

lemma huangSurfaceArea_eq_actual {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry.{u,v,w} G H)
    (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) :
    ((A.ambient.model g n X).surface.area Set.univ).toReal = huangSurfaceArea g n := by
  let F := A.ambient.model g n X
  have he := F.euler_eq
  have ht := A.ambient.topology g n X
  have hb := A.ambient.cusped g n X
  change F.genus = g ∧ F.cusps = n at ht
  change F.boundaries = 0 at hb
  rw [ht.1, ht.2, hb] at he
  have hr : (F.negativeEuler : ℝ) = 2 * (g : ℝ) - 2 + (n : ℝ) := by
    have hh : (F.negativeEuler : ℝ) + 2 = 2 * (g : ℝ) + (n : ℝ) := by exact_mod_cast he
    linarith
  change (F.surface.area Set.univ).toReal = _
  rw [F.gauss_bonnet, ENNReal.toReal_ofReal (by positivity), hr]
  rfl

lemma critical_count_exponential_bound (g n Q : ℕ) (κ : ℝ)
    (hg : 3 ≤ g) (hn : n ≤ g) (hQ : (Q : ℝ) ^ 2 ≤ g)
    (hκ : 3 * log (g : ℝ) ≤ κ * Q) :
    ((g : ℝ) + (n : ℝ) * (Q : ℝ) ^ 2) * exp (-κ * Q) ≤
      2 * (n + 1 : ℝ) ^ 2 / (g : ℝ) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hng : (n : ℝ) ≤ g := by exact_mod_cast hn
  have hnum : (g : ℝ) + (n : ℝ) * (Q : ℝ) ^ 2 ≤ 2 * (g : ℝ) ^ 2 := by
    have hh := mul_le_mul hng hQ (sq_nonneg (Q : ℝ)) hg0.le
    nlinarith
  have he : exp (-κ * Q) ≤ 1 / (g : ℝ) ^ 3 := by
    calc
      _ ≤ exp (-(3 * log (g : ℝ))) := exp_le_exp.mpr (by nlinarith)
      _ = _ := by
        have hh : exp (3 * log (g : ℝ)) = (g : ℝ) ^ 3 := by
          simpa using exp_log_power (g : ℝ) hg0 3
        simpa only [exp_neg, one_div] using congrArg (fun x : ℝ => x⁻¹) hh
  calc
    _ ≤ (2 * (g : ℝ) ^ 2) * (1 / (g : ℝ) ^ 3) := by gcongr
    _ = 2 / (g : ℝ) := by field_simp
    _ ≤ _ := by apply div_le_div_of_nonneg_right _ hg0.le; nlinarith

lemma critical_count_truncation_bound (g n Q : ℕ) (L : ℝ)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (hL : 2 * log (g : ℝ) ≤ L * Q) :
    (n : ℝ) / (huangSurfaceArea g n * huangTruncationHeight L Q) ≤
      (n + 1 : ℝ) ^ 2 / (g : ℝ) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have harea : (n : ℝ) ≤ huangSurfaceArea g n := by
    unfold huangSurfaceArea
    have hh : (n : ℝ) ≤ 2 * (g : ℝ) - 2 + (n : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have hh' : (n : ℝ) ≤ 2 * Real.pi * (n : ℝ) :=
      le_mul_of_one_le_left hn0.le (by linarith [Real.two_le_pi])
    exact hh'.trans hm
  have hheight : (g : ℝ) ^ 2 ≤ huangTruncationHeight L Q := by
    have he : (g : ℝ) ^ 2 ≤ exp (L * Q) := by
      calc
        _ = exp (2 * log (g : ℝ)) := by
          simpa using (exp_log_power (g : ℝ) hg0 2).symm
        _ ≤ _ := exp_le_exp.mpr hL
    unfold huangTruncationHeight
    linarith [exp_pos (L * Q)]
  have ha0 : 0 < huangSurfaceArea g n := hn0.trans_le harea
  have hh0 : 0 < huangTruncationHeight L Q := by unfold huangTruncationHeight; positivity
  have hprod : (n : ℝ) * (g : ℝ) ^ 2 ≤ huangSurfaceArea g n * huangTruncationHeight L Q :=
    mul_le_mul harea hheight (sq_nonneg _) ha0.le
  apply (div_le_div_iff₀ (mul_pos ha0 hh0) hg0).mpr
  have hsq : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
  calc
    _ ≤ (n : ℝ) * (g : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hn0.le
    _ ≤ _ := hprod
    _ ≤ _ := le_mul_of_one_le_left (mul_pos ha0 hh0).le hsq

end WP.V5.Spectral
