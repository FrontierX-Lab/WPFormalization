import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedGenusCriticalRatioBound
import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedPlanarAllocationLimit
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.CauchyKernel
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.SingleCap

/-! A true ALL-k majorant for the actual planar physical density at each
fixed genus g>=2. The constant depends on g; no diagonal genus-uniform
claim is made. Its k-majorant is the already summable CRITICAL cap series. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.BoundaryGraph
open WP.V5.CoefficientsVolume.PlanarCap

lemma positive_genus_parent_coefficient_pos (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g n : ℕ) (hg : 1 ≤ g) (hn : 1 ≤ n) :
    0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) := by
  have hs : Stable g n := by unfold Stable; omega
  rw [parent_coefficient_geometric P G g n hn hs]
  exact div_pos (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs hn)
    (by positivity)

lemma fixed_genus_all_cusp_coefficient_ratio (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 1 ≤ g) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        realCoeff (iteratedDeriv 1 (Phi P g)) (n - k) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤ C * xCritical ^ (k - 1) := by
  obtain ⟨C, hC, N, hN⟩ := fixed_positive_genus_all_index_critical_ratio P G g hg
  refine ⟨C, hC, N + 1, by omega, ?_⟩
  intro n hn k hk hkn
  have hden := positive_genus_parent_coefficient_pos P G g n hg (by omega)
  have hratio := hN (n - 1) (by omega) (n - k) (by omega)
  have hpow : xCritical ^ (n - 1) = xCritical ^ (n - k) * xCritical ^ (k - 1) := by
    rw [← pow_add, show n - k + (k - 1) = n - 1 by omega]
  have he : realCoeff (iteratedDeriv 1 (Phi P g)) (n - k) /
      realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) =
      ((realCoeff (iteratedDeriv 1 (Phi P g)) (n - k) * xCritical ^ (n - k)) /
        (realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) * xCritical ^ (n - 1))) *
          xCritical ^ (k - 1) := by
    rw [hpow]
    field_simp [hden.ne', Analysis.xCritical_pos_parameter.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_right hratio (pow_nonneg Analysis.xCritical_pos_parameter.le _)

lemma allocation_normalized_coefficient_identity (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g n k : ℕ)
    (hg : 2 ≤ g) (hn : 1 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) (L : ℝ) (hL : 0 ≤ L) :
    planarAllocationDensity P g n k L / (n : ℝ) =
      (1 / (2 * Real.pi ^ 2)) * boundaryCoefficient P G 0 1 (fun _ => L) k *
        (boundaryCoefficient P G g 1 (fun _ => L) (n - k) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)) := by
  have he := planar_density_term_coefficient P G g n k hg hn hk hkn L hL
  change planarAllocationDensity P g n k L = _ at he
  rw [he]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hden := positive_genus_parent_coefficient_pos P G g n (by omega) hn
  field_simp

lemma allocation_majorant_of_coefficient_ratio (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g n k : ℕ)
    (hg : 2 ≤ g) (hn1 : 1 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (L : ℝ) (hL : 0 ≤ L) (C : ℝ) (hC : 0 < C)
    (hratio : realCoeff (iteratedDeriv 1 (Phi P g)) (n - k) /
      realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤ C * xCritical ^ (k - 1)) :
    0 ≤ planarAllocationDensity P g n k L / (n : ℝ) ∧
      planarAllocationDensity P g n k L / (n : ℝ) ≤
        (C / ((2 * Real.pi ^ 2) * xCritical)) * Real.exp L *
          (primitivePlanarWeight P k * xCritical ^ k) := by
  have hxc := Analysis.xCritical_pos_parameter
  have hden := positive_genus_parent_coefficient_pos P G g n (by omega) hn1
  have hroot := boundary_coefficient_sandwich P G g 1 (by omega) (fun _ => L)
    (fun _ => hL) (n - k)
  have hcap := boundary_coefficient_sandwich P G 0 1 (by omega) (fun _ => L)
    (fun _ => hL) k
  have hc := planar_phi_first_cap_coefficient P (k - 2)
  rw [show k - 2 + 2 = k by omega] at hc
  simp only [boundaryBudget, Fin.sum_univ_one, hc] at hroot hcap
  have hw : 0 ≤ primitivePlanarWeight P k := by
    simpa only [show k - 2 + 2 = k by omega] using primitive_planar_weight_nonneg P (k - 2)
  have hrr : boundaryCoefficient P G g 1 (fun _ => L) (n - k) /
      realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤
      Real.exp (L / 2) * (C * xCritical ^ (k - 1)) := by
    calc
      _ ≤ (Real.exp (L / 2) * realCoeff (iteratedDeriv 1 (Phi P g)) (n - k)) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) :=
        div_le_div_of_nonneg_right hroot.2.2 hden.le
      _ = Real.exp (L / 2) * (realCoeff (iteratedDeriv 1 (Phi P g)) (n - k) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
  rw [allocation_normalized_coefficient_identity P G g n k hg hn1 hk hkn L hL]
  refine ⟨mul_nonneg (mul_nonneg (by positivity) hcap.1) (div_nonneg hroot.1 hden.le), ?_⟩
  have hmajor := mul_le_mul hcap.2.2 hrr (div_nonneg hroot.1 hden.le)
    (mul_nonneg (Real.exp_pos _).le hw)
  calc
    _ ≤ (1 / (2 * Real.pi ^ 2)) *
        ((Real.exp (L / 2) * primitivePlanarWeight P k) *
          (Real.exp (L / 2) * (C * xCritical ^ (k - 1)))) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmajor
        (show 0 ≤ 1 / (2 * Real.pi ^ 2) by positivity)
    _ = (C / ((2 * Real.pi ^ 2) * xCritical)) * Real.exp L *
        (primitivePlanarWeight P k * xCritical ^ k) := by
      have he : Real.exp L = Real.exp (L / 2) * Real.exp (L / 2) := by
        rw [← Real.exp_add, show L / 2 + L / 2 = L by ring]
      have hx : xCritical ^ k = xCritical ^ (k - 1) * xCritical := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [he, hx]
      field_simp

theorem fixed_genus_all_allocation_majorant (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 2 ≤ g)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ k : ℕ, 2 ≤ k → k ≤ n → ∀ L ∈ Icc (0 : ℝ) L₀,
        0 ≤ planarAllocationDensity P g n k L / (n : ℝ) ∧
        planarAllocationDensity P g n k L / (n : ℝ) ≤ D * singleCapMajorant P 0 k := by
  have _ := hL₀
  have hxc := Analysis.xCritical_pos_parameter
  obtain ⟨C, hC, N, hN, hratio⟩ := fixed_genus_all_cusp_coefficient_ratio P G g (by omega)
  let D := (C / ((2 * Real.pi ^ 2) * xCritical)) * Real.exp L₀
  refine ⟨D, by dsimp [D]; positivity, N, hN, ?_⟩
  intro n hn k hk hkn L hL
  have hh := allocation_majorant_of_coefficient_ratio P G g n k hg (hN.trans hn) hk hkn
    L hL.1 C hC (hratio n hn k (by omega) hkn)
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hw : 0 ≤ primitivePlanarWeight P k := by
    simpa only [show k - 2 + 2 = k by omega] using primitive_planar_weight_nonneg P (k - 2)
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL.2)
    (show 0 ≤ C / ((2 * Real.pi ^ 2) * xCritical) by positivity))
      (mul_nonneg hw (pow_nonneg hxc.le k))
  simpa only [D, singleCapMajorant, ite_eq_left hk, zero_div, Real.exp_zero, one_mul] using hu

end WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
