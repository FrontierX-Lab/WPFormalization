import Papers.WP.Proof.Local.SourceRootFunctional.SublinearTailSaddle
import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.TruncatedEvaluation
import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.PatternPrefactor
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.ParentSaddle
import Papers.WP.Proof.Intersection.Uniqueness

/-! The actual saddle evaluation of one fixed-pattern sector in Appendix S.
A sector uses either the parent saddle on every factor or a common larger
radius on precisely the outer cusp factors. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace WP.V5.RootFunctional

open Finset Set WP.Analysis WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.CriticalMovingNumerics
open WP.V5.Stage1.SublinearEnvelope WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation

universe u v w

/-- Topological factorial product divided by the parent factorial in
(S.9) and (S.11). It uses exactly the stable-before-labeling vertices. -/
def sublinearTopologyFactor (D : ComplementaryAllocation) : ℝ :=
  (∏ j ∈ D.stableVertices, ((complexity (D.genus j) (D.degree j) - 1).factorial : ℝ)) /
    ((2 * D.g - 2).factorial : ℝ)

/-- For a fixed carrier and stratum, evaluation at the actual saddle reduces
the original WP weight to a finite sum of its actual topological factorial
products. The low sector uses precisely the surviving exterior cusp power
`ell`; the choice `ell = 0` evaluates the exterior factors at the saddle
itself and works without an exterior genus restriction. -/
theorem sublinear_label_sector_at_saddle :
    ∃ (C : ℝ) (n₀ M : ℕ), 4 ≤ C ∧ 2 ≤ n₀ ∧ 1 ≤ M ∧
      ∀ {ι : Type w} (s : Finset ι) (data : ι → ComplementaryAllocation)
        (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
        (r g n h a k sigma b B ell : ℕ),
        let m := 2 * h + a + k - 2
        let t := r + m
        let x := primitiveSaddleX g n
        1 ≤ m → n₀ ≤ n → C * ((n + t ^ 2 : ℕ) : ℝ) ≤ g →
        ell ≤ r →
        (∀ i ∈ s, ((data i).g, (data i).n, (data i).carrierGenus, (data i).carrierCusps,
            (data i).slots, (data i).selfPairs, (data i).blocks) = (g, n, h, a, k, sigma, b)) →
        (∀ i ∈ s, a + outsideForcedCusps (data i) = B) →
        (ell = 0 ∨ ∀ i ∈ s, extraCuspThreshold (data i) r = ell ∧
          (data i).outsideTopology.toNat ≤ r) →
        n / (16 * (g : ℝ)) ≤ x ∧ x ≤ (n : ℝ) / g ∧
          (∑ i ∈ s, sublinearTailWeight (data i) P G r) ≤
            (((M * t : ℕ) : ℝ) ^ (M * t)) * ((n : ℝ) * x ^ ((B : ℤ) - 1 + (ell : ℤ))) *
              (∑ i ∈ s, sublinearTopologyFactor (data i)) := by
  obtain ⟨K, Cs, ns, hK, hCs, hns, hLabel⟩ := sum_sublinear_label_at_saddle
  obtain ⟨c, Cp, np, x₀, y, _, hCp, hnp, hx₀, hxy, hyc, hParent⟩ := sublinear_parent_mass
  let C := max 4 (max Cs Cp)
  let n₀ := max ns np
  have hC : 4 ≤ C := le_max_left _ _
  have hCsC : Cs ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCpC : Cp ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hn₀ : 2 ≤ n₀ := hns.trans (le_max_left _ _)
  by_cases hP : Nonempty PsiTheory
  · obtain ⟨P₀⟩ := hP
    have hy : 0 < y := hx₀.trans hxy
    obtain ⟨Ce, hCe, hEval⟩ := allocation_truncated_saddle_evaluation_bound P₀ y ⟨hy.le, hyc⟩
    obtain ⟨Cc, hCc, hCarrier⟩ := wp_carrier_prefactor_bound P₀
    let A := max Ce Cc
    let L := max 1 y⁻¹
    have hCe₁ : 1 ≤ Ce := by linarith
    have hA : 1 ≤ A := hCe₁.trans (le_max_left _ _)
    have hL : 1 ≤ L := le_max_left _ _
    obtain ⟨M, hM, hAbsorb⟩ := allocation_saddle_prefactor_absorb A K L hA hL
    refine ⟨C, n₀, M, hC, hn₀, hM, ?_⟩
    intro ι s data P G r g n h a k sigma b B ell
    dsimp only
    intro hm hn hgen hell hCommon hB hLow
    have hP' : P = P₀ := P.eq_of_unique P₀
    subst P
    let m := 2 * h + a + k - 2
    let t := r + m
    let x := primitiveSaddleX g n
    let Y := if ell = 0 then x else y
    let v (i : ι) := (realSeriesValue (sublinearTruncatedSeries (data i) P₀ r) (x : ℂ)).re
    let F := markedF P₀ g 1 x
    let pref := ((2 * Real.pi ^ 2) ^ ((sigma : ℤ) - k) / (a.factorial : ℝ)) *
      (cuspVolume G h (a + k) / (2 * Real.pi ^ 2) ^ dimension h (a + k))
    let Q := (((M * t : ℕ) : ℝ) ^ (M * t))
    have hn2 := hn₀.trans hn
    have hngen : C * (n : ℝ) ≤ g := by
      have hle : (n : ℝ) ≤ ((n + t ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n (t ^ 2)
      exact (mul_le_mul_of_nonneg_left hle (by linarith)).trans hgen
    have hng : (n : ℝ) ≤ g := by
      calc
        (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
        _ ≤ g := hngen
    have hng' : n ≤ g := by exact_mod_cast hng
    have hg₁ : 1 ≤ g := by omega
    have hxSpec := literal_parent_saddle_spec g n hg₁ hn2
    have hxBounds := hParent P₀ g n ((le_max_right _ _).trans hn)
      ((mul_le_mul_of_nonneg_right hCpC (Nat.cast_nonneg n)).trans hngen) x hxSpec.1 hxSpec.2
    have hxpos : 0 < x := hxSpec.1.1
    have hxMem : x ∈ Icc 0 y := ⟨hxpos.le, hxBounds.2.2.1.trans hxy.le⟩
    have hYMem : Y ∈ Icc 0 y := by
      by_cases he : ell = 0
      · simpa [Y, he] using hxMem
      · simp [Y, he, hy.le]
    have hXY : x ≤ Y := by
      by_cases hzero : ell = 0
      · simp [Y, hzero]
      · simpa [Y, hzero] using hxMem.2
    have hYpos := hxpos.trans_le hXY
    have hxDisk : ‖(x : ℂ)‖ < xCritical := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos]
      exact hxSpec.1.2
    have hu : m + 2 ≤ g := by
      have htm : m ≤ t := Nat.le_add_left _ _
      have ht : 1 ≤ t := hm.trans htm
      have hsq : t ≤ t ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right t ht
      have hN : (n + t ^ 2 : ℕ) ≤ g := by
        have he : ((n + t ^ 2 : ℕ) : ℝ) ≤ g := by
          calc
            _ = 1 * ((n + t ^ 2 : ℕ) : ℝ) := (one_mul _).symm
            _ ≤ C * ((n + t ^ 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ ≤ _ := hgen
        exact_mod_cast he
      omega
    have hCarrierIndex : 2 * h + k ≤ g := by
      dsimp only [m] at hu
      omega
    have hcommon (i : ι) (hi : i ∈ s) :
        (data i).g = g ∧ (data i).carrierComplexity.toNat = m ∧
          (data i).blocks = b ∧ (data i).carrierCusps = a ∧
          (data i).carrierGenus = h ∧ (data i).slots = k ∧ (data i).selfPairs = sigma := by
      obtain ⟨hg, hn, hh, ha, hk, hσ, hb⟩ :
          (data i).g = g ∧ (data i).n = n ∧ (data i).carrierGenus = h ∧
            (data i).carrierCusps = a ∧ (data i).slots = k ∧
              (data i).selfPairs = sigma ∧ (data i).blocks = b := by
        simpa only [Prod.mk.injEq] using hCommon i hi
      have hcm : (data i).carrierComplexity.toNat = m := by
        unfold carrierComplexity m
        rw [hh, ha, hk]
        omega
      exact ⟨hg, hcm, hb, ha, hh, hk, hσ⟩
    have hRealSum :
        (realSeriesValue (∑ i ∈ s, sublinearTruncatedSeries (data i) P₀ r) (x : ℂ)).re / F =
          ∑ i ∈ s, v i / F := by
      rw [realSeriesValue_sum_sublinearTruncatedSeries s data P₀ r _ hxDisk]
      change Complex.reCLM (∑ i ∈ s, realSeriesValue (sublinearTruncatedSeries (data i) P₀ r)
        (x : ℂ)) / F = _
      rw [map_sum, sum_div]
      rfl
    have hbound := hLabel s data P₀ G r g n h a k sigma b ((le_max_left _ _).trans hn)
      ((mul_le_mul_of_nonneg_right hCsC (Nat.cast_nonneg n)).trans hngen)
      hCarrierIndex hCommon x hxSpec.1 hxSpec.2
    have hweight :
        (∑ i ∈ s, sublinearTailWeight (data i) P₀ G r) ≤
          ∑ i ∈ s, (n * pref * (K * Real.sqrt b * x ^ ((a : ℤ) - 1))) * (v i / F) := by
      refine hbound.trans_eq ?_
      change (((n : ℝ) * (2 * Real.pi ^ 2) ^ ((sigma : ℤ) - k) / (a.factorial : ℝ)) *
        (cuspVolume G h (a + k) / (2 * Real.pi ^ 2) ^ dimension h (a + k))) *
        (K * Real.sqrt b * x ^ ((a : ℤ) - 1) *
          ((realSeriesValue (∑ i ∈ s, sublinearTruncatedSeries (data i) P₀ r) (x : ℂ)).re / F)) = _
      rw [hRealSum, ← mul_sum]
      dsimp only [pref]
      simp only [div_eq_mul_inv]
      ac_rfl
    refine ⟨hxBounds.1, hxBounds.2.1, hweight.trans ?_⟩
    change (∑ i ∈ s, (↑n * pref * (K * √↑b * x ^ ((a : ℤ) - 1))) * (v i / F)) ≤
      Q * (↑n * x ^ ((B : ℤ) - 1 + (ell : ℤ))) * ∑ i ∈ s, sublinearTopologyFactor (data i)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    let D := data i
    let w := D.stableVertices.card
    let J := 3 * (m + D.blocks) + w + 2 +
      (if Y = x then 0 else 5 * (D.outsideTopology.toNat + (w - 1))) + D.blocks
    let fp := sublinearTopologyFactor D
    obtain ⟨hgD, hmD, hbD, haD, hhD, hkD, hσD⟩ := hcommon i hi
    change D.g = g at hgD
    change D.carrierComplexity.toNat = m at hmD
    change D.blocks = b at hbD
    change D.carrierCusps = a at haD
    change D.carrierGenus = h at hhD
    change D.slots = k at hkD
    change D.selfPairs = sigma at hσD
    have hParentGenus : D.carrierComplexity.toNat + 2 ≤ D.g := by rw [hmD, hgD]; exact hu
    have hJ : Y ≠ x → D.outsideTopology.toNat ≤ r := by
      intro hnY
      rcases hLow with hzero | hlow
      · simp [Y, hzero] at hnY
      · exact (hlow i hi).2
    have hfp : 0 ≤ fp := by unfold fp sublinearTopologyFactor; positivity
    have hEval' : v i / F ≤ x ^ outsideForcedCusps D * (x / Y) ^ extraCuspThreshold D r *
        (Ce ^ J * √↑w * fp) := by
      simpa only [v, F, J, w, fp, sublinearTopologyFactor, hgD, hmD] using
        hEval D r hParentGenus x Y hxMem hYMem hxpos hXY
    have hPower : (x / Y) ^ extraCuspThreshold D r ≤ x ^ ell * L ^ r := by
      by_cases he : ell = 0
      · simp only [Y, he, ite_true, div_self hxpos.ne', one_pow, pow_zero, one_mul]
        exact one_le_pow₀ hL
      · have hT : extraCuspThreshold D r = ell := ((hLow.resolve_left he) i hi).1
        rw [hT, div_pow, div_eq_mul_inv, ← inv_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hYeq : Y = y := ite_eq_right he
        have hyL : Y⁻¹ ≤ L := by rw [hYeq]; exact le_max_right _ _
        exact (pow_le_pow_left₀ (inv_nonneg.mpr hYpos.le) hyL _).trans
          (pow_le_pow_right₀ hL hell)
    have hCe0 : 0 ≤ Ce := by linarith
    have hA0 : 0 ≤ A := zero_le_one.trans hA
    have hxpow : 0 ≤ x ^ outsideForcedCusps D := pow_nonneg hxpos.le _
    have hTilt0 : 0 ≤ x ^ ell * L ^ r :=
      mul_nonneg (pow_nonneg hxpos.le _) (pow_nonneg (zero_le_one.trans hL) _)
    have hCeTerm0 : 0 ≤ Ce ^ J * √↑w * fp :=
      mul_nonneg (mul_nonneg (pow_nonneg hCe0 _) (Real.sqrt_nonneg _)) hfp
    have hATerm0 : 0 ≤ A ^ J * √↑w * fp :=
      mul_nonneg (mul_nonneg (pow_nonneg hA0 _) (Real.sqrt_nonneg _)) hfp
    have hTermA := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCe0 (le_max_left Ce Cc) J)
        (Real.sqrt_nonneg (w : ℝ))) hfp
    have hEvalA : v i / F ≤ (x ^ outsideForcedCusps D * (x ^ ell * L ^ r)) *
        (A ^ J * √↑w * fp) :=
      hEval'.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hPower hxpow) hTermA hCeTerm0
        (mul_nonneg hxpow hTilt0))
    have hCarrier' := hCarrier G D
    rw [haD, hhD, hkD, hσD, hmD] at hCarrier'
    have hPref0 : 0 ≤ pref := by unfold pref cuspVolume wpVolume; positivity
    have hPrefA : pref ≤ A ^ (m + 1) * ((m - 1).factorial : ℝ) :=
      hCarrier'.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith : 0 ≤ Cc) (le_max_right Ce Cc) _) (by positivity))
    have hCst : K * √↑b * (A ^ J * √↑w) *
        (A ^ (m + 1) * ((m - 1).factorial : ℝ)) * L ^ r ≤ Q := by
      have he : K * √↑D.blocks * (A ^ J * √↑w) *
          (A ^ (m + 1) * ((m - 1).factorial : ℝ)) * L ^ r ≤ Q := by
        simpa only [Q, t, J, w, hmD, Nat.add_comm m r] using hAbsorb D r x Y hJ
      simpa only [hbD] using he
    have hExp : (B : ℤ) - 1 + (ell : ℤ) =
        ((a : ℤ) - 1) + (outsideForcedCusps D : ℤ) + (ell : ℤ) := by
      have hs : (a : ℤ) + (outsideForcedCusps D : ℤ) = (B : ℤ) := by
        exact_mod_cast hB i hi
      omega
    rw [hExp, zpow_add₀ hxpos.ne', zpow_add₀ hxpos.ne', zpow_natCast, zpow_natCast]
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hKx : 0 ≤ K * √↑b * x ^ ((a : ℤ) - 1) :=
      mul_nonneg (mul_nonneg hK.le (Real.sqrt_nonneg _)) (zpow_nonneg hxpos.le _)
    have hCommonProduct : 0 ≤ (x ^ outsideForcedCusps D * (x ^ ell * L ^ r)) *
        (A ^ J * √↑w * fp) := mul_nonneg (mul_nonneg hxpow hTilt0) hATerm0
    calc
      _ ≤ (n * pref * (K * √↑b * x ^ ((a : ℤ) - 1))) *
          ((x ^ outsideForcedCusps D * (x ^ ell * L ^ r)) * (A ^ J * √↑w * fp)) :=
        mul_le_mul_of_nonneg_left hEvalA (mul_nonneg (mul_nonneg hn0 hPref0) hKx)
      _ ≤ (n * (A ^ (m + 1) * ((m - 1).factorial : ℝ)) *
          (K * √↑b * x ^ ((a : ℤ) - 1))) *
          ((x ^ outsideForcedCusps D * (x ^ ell * L ^ r)) * (A ^ J * √↑w * fp)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPrefA hn0)
            hKx) hCommonProduct
      _ = (K * √↑b * (A ^ J * √↑w) * (A ^ (m + 1) * ((m - 1).factorial : ℝ)) * L ^ r) *
          (n * (x ^ ((a : ℤ) - 1) * x ^ outsideForcedCusps D * x ^ ell)) * fp := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCst
        (mul_nonneg hn0 (mul_nonneg (mul_nonneg (zpow_nonneg hxpos.le _) hxpow)
          (pow_nonneg hxpos.le _)))) hfp
  · exact ⟨C, n₀, 1, hC, hn₀, le_rfl, fun _ _ P => (hP ⟨P⟩).elim⟩

end WP.V5.RootFunctional
