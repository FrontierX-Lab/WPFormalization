import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedGenusAllAllocationMajorant

/-! The original ALL-k coefficient identity and summable-cap majorant are
valid at every positive genus: even at k=n the root has its genuine boundary. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseTorus
open WP WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.BoundaryGraph
open WP.V5.CoefficientsVolume.PlanarCap
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

lemma positive_genus_density_term_coefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (g n k : ℕ) (hg : 1 ≤ g) (hn : 1 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (L : ℝ) (hL : 0 ≤ L) :
    (n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ))*
      oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L=
      (n : ℝ)/((2*Real.pi^2)*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))*
        (boundaryCoefficient P G 0 1 (fun _ => L) k*
          boundaryCoefficient P G g 1 (fun _ => L) (n-k)) := by
  have hs : Stable g n := by unfold Stable;omega
  have hsr : Stable g (n-k+1) := by unfold Stable;omega
  have hsc : Stable 0 (k+1) := by unfold Stable;omega
  rw [boundary_coefficient_end P G 0 k hsc L hL,
    boundary_coefficient_end P G g (n-k) hsr L hL,
    parent_coefficient_geometric P G g n hn hs,
    WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
  have hdim : dimension g n=dimension 0 (k+1)+dimension g (n-k+1)+1 := by
    unfold dimension;omega
  have hpow : (2*Real.pi^2)^(dimension g n)=
      (2*Real.pi^2)^(dimension 0 (k+1))*(2*Real.pi^2)^(dimension g (n-k+1))*(2*Real.pi^2) := by
    rw [hdim,pow_add,pow_add,pow_one]
  rw [hpow]
  have hV : volumeModel P g n≠0 := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs (by omega)).ne'
  have hp : (2*Real.pi^2 : ℝ)≠0 := by positivity
  have hfact : ((n-k).factorial : ℝ)*(n.descFactorial k : ℝ)=
      (n : ℝ)*((n-1).factorial : ℝ) := by
    have h := Nat.factorial_mul_descFactorial hkn
    have hnf : n.factorial=n*(n-1).factorial := by
      cases n with
      | zero => omega
      | succ n => simp only [Nat.factorial_succ,Nat.add_sub_cancel]
    rw [hnf] at h
    exact_mod_cast h
  have hf0 : (k.factorial : ℝ)≠0 := by positivity
  have hf1 : ((n-k).factorial : ℝ)≠0 := by positivity
  have hf2 : ((n-1).factorial : ℝ)≠0 := by positivity
  field_simp [hV,hp,hf0,hf1,hf2]
  nlinarith [congrArg (fun t : ℝ => t*oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L) hfact]


lemma positive_genus_normalized_coefficient_identity (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g n k : ℕ)
    (hg : 1 ≤ g) (hn : 1 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) (L : ℝ) (hL : 0 ≤ L) :
    planarAllocationDensity P g n k L / (n : ℝ) =
      (1 / (2 * Real.pi ^ 2)) * boundaryCoefficient P G 0 1 (fun _ => L) k *
        (boundaryCoefficient P G g 1 (fun _ => L) (n - k) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)) := by
  have he := positive_genus_density_term_coefficient P G g n k hg hn hk hkn L hL
  change planarAllocationDensity P g n k L = _ at he
  rw [he]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hden := positive_genus_parent_coefficient_pos P G g n (by omega) hn
  field_simp

lemma positive_genus_majorant_of_coefficient_ratio (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g n k : ℕ)
    (hg : 1 ≤ g) (hn1 : 1 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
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
  rw [positive_genus_normalized_coefficient_identity P G g n k hg hn1 hk hkn L hL]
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

theorem positive_genus_all_allocation_majorant (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 1 ≤ g)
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
  have hh := positive_genus_majorant_of_coefficient_ratio P G g n k hg (hN.trans hn) hk hkn
    L hL.1 C hC (hratio n hn k (by omega) hkn)
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hw : 0 ≤ primitivePlanarWeight P k := by
    simpa only [show k - 2 + 2 = k by omega] using primitive_planar_weight_nonneg P (k - 2)
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL.2)
    (show 0 ≤ C / ((2 * Real.pi ^ 2) * xCritical) by positivity))
      (mul_nonneg hw (pow_nonneg hxc.le k))
  simpa only [D, singleCapMajorant, ite_eq_left hk, zero_div, Real.exp_zero, one_mul] using hu

end WP.V5.Stage1.RegularizedHeat.CuspDenseTorus
