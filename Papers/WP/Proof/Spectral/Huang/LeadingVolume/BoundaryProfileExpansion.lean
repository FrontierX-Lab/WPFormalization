import Papers.WP.Proof.Spectral.Huang.LeadingVolume.BoundaryDegreePolynomialMoments
import Papers.WP.Proof.HigherOrder.RecursiveRemainderProof

/-! Transfer pointwise all-order normalized intersection estimates to the
actual boundary volume. The sum of the physical lengths controls the
exponential term at its original rate. -/

noncomputable section
universe u v
namespace WP
open Finset HigherOrder WP.External

theorem boundaryDegreeWeight_tsum_abs_polynomial_le (p k : ℕ) (L : Fin p → ℝ)
    (hL : ∀ i, 0 ≤ L i) (f : (Fin p → ℕ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ d, |f d| ≤ C * (1 + ∑ i, (d i : ℝ)) ^ k) :
    Summable (fun d => f d * boundaryDegreeWeight p L d) ∧
    |∑' d, f d * boundaryDegreeWeight p L d| ≤
      C * (Real.exp 2 * (k.factorial : ℝ) * (1 + ∑ i, L i)^k *
        Real.exp ((∑ i, L i) / 2)) := by
  have hm := boundaryDegreeWeight_polynomial_moment p k L hL
  have hMajor := hm.1.mul_left C
  have hp (d : Fin p → ℕ) : |f d * boundaryDegreeWeight p L d| ≤
      C * ((1 + ∑ i, (d i : ℝ))^k * boundaryDegreeWeight p L d) := by
    rw [abs_mul, abs_of_nonneg (boundaryDegreeWeight_nonneg p L d), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf d) (boundaryDegreeWeight_nonneg p L d)
  have hs := hMajor.of_nonneg_of_le (fun d => abs_nonneg (f d * boundaryDegreeWeight p L d)) hp
  have hn : Summable (fun d => ‖f d * boundaryDegreeWeight p L d‖) := by
    simpa only [Real.norm_eq_abs] using hs
  refine ⟨hn.of_norm, ?_⟩
  calc
    _ ≤ ∑' d, |f d * boundaryDegreeWeight p L d| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' d, C * ((1 + ∑ i, (d i : ℝ))^k * boundaryDegreeWeight p L d) :=
      hs.tsum_le_tsum hp hMajor
    _ = C * ∑' d, (1 + ∑ i, (d i : ℝ))^k * boundaryDegreeWeight p L d := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hm.2 hC

/-- The coefficient is the actual boundary series of normalized intersection
coefficients at the physical parameter zero. -/
def physicalBoundaryProfileCoefficient (P : PsiTheory) (p : ℕ)
    (L : Fin p → ℝ) (j : ℕ) : ℝ :=
  ∑' d : Fin p → ℕ, profileCoefficient P 0 (List.ofFn d) j * boundaryDegreeWeight p L d

theorem physicalBoundaryProfileCoefficient_zero (P : PsiTheory) (p : ℕ) (L : Fin p → ℝ) :
    physicalBoundaryProfileCoefficient P p L 0 = ∏ i, boundaryFactor 0 (L i) := by
  simp only [physicalBoundaryProfileCoefficient, profileCoefficient_zero, one_mul,
    boundaryDegreeWeight_tsum]

private theorem profileOrderWeight_mul_bound (p j M : ℕ) (hp : 1 ≤ p) (d : Fin p → ℕ) :
    profileOrderWeight (M : ℝ) j (List.ofFn d) ≤
      ((p : ℝ) + (M : ℝ) * j) * (1 + ∑ i, (d i : ℝ)) := by
  unfold profileOrderWeight
  rw [List.length_ofFn, List.sum_ofFn, Nat.cast_sum]
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hD : 0 ≤ ∑ i, (d i : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hScale : 0 ≤ (p : ℝ) + (M : ℝ) * j - 1 := by
    nlinarith only [hpR, mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Nat.cast_nonneg (α := ℝ) j)]
  nlinarith only [mul_nonneg hScale hD]

/-- All original normalized boundary volumes have the exact physical
length envelope at every finite order. The cusp dependence here is
quadratic per algebraic order. -/
theorem actual_boundary_profile_expansion {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ C B : ℝ, ∃ M : ℕ, 0 < C ∧ 0 < B ∧ 2 ≤ M ∧
      (∀ p : ℕ, 1 ≤ p → ∀ L : Fin p → ℝ, (∀ i, 0 ≤ L i) → ∀ j : ℕ,
        Summable (fun d : Fin p → ℕ =>
          profileCoefficient P 0 (List.ofFn d) j * boundaryDegreeWeight p L d) ∧
        |physicalBoundaryProfileCoefficient P p L j| ≤
          C * B^j * ((p : ℝ) + (M : ℝ) * j)^(2*j) * ((2*j).factorial : ℝ) *
            (1 + ∑ i, L i)^(2*j) * Real.exp ((∑ i, L i) / 2)) ∧
      (∀ g p : ℕ, Stable g p → 1 ≤ p → ∀ L : Fin p → ℝ, (∀ i, 0 ≤ L i) →
        ∀ J : ℕ, 1 ≤ J →
        |wpVolume G g p L / cuspVolume G g p -
          ∑ j ∈ range J, physicalBoundaryProfileCoefficient P p L j / (complexity g p : ℝ)^j| ≤
          C * B^J * ((p : ℝ) + (M : ℝ) * J)^(2*J) * ((2*J).factorial : ℝ) /
            (complexity g p : ℝ)^J * (1 + ∑ i, L i)^(2*J) * Real.exp ((∑ i, L i) / 2)) := by
  obtain ⟨A, B₁, M₁, hA, hB₁, hM₁, hCoeff, _⟩ := canonical_real_coefficient_bounds P
  obtain ⟨D, B₂, M₂, hD, hB₂, hM₂, hRem, _⟩ := canonical_uniform_recursive_remainders P
  let C := (A + D) * Real.exp 2
  let B := B₁ + B₂
  let M := max M₁ M₂
  have hB₁B : B₁ ≤ B := by unfold B; linarith
  have hB₂B : B₂ ≤ B := by unfold B; linarith
  have hW (m p j : ℕ) (hm : m ≤ M) (hp : 1 ≤ p) (d : Fin p → ℕ) :
      profileOrderWeight (m : ℝ) j (List.ofFn d)^(2*j) ≤
        (((p : ℝ) + (M : ℝ) * j) * (1 + ∑ i, (d i : ℝ)))^(2*j) := by
    apply pow_le_pow_left₀ (by unfold profileOrderWeight; positivity)
    refine (profileOrderWeight_mul_bound p j m hp d).trans ?_
    gcongr
  have hCoefficient (p : ℕ) (hp : 1 ≤ p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (j : ℕ) :
      Summable (fun d : Fin p → ℕ => profileCoefficient P 0 (List.ofFn d) j * boundaryDegreeWeight p L d) ∧
      |physicalBoundaryProfileCoefficient P p L j| ≤
        C * B^j * ((p : ℝ) + (M : ℝ) * j)^(2*j) * ((2*j).factorial : ℝ) *
          (1 + ∑ i, L i)^(2*j) * Real.exp ((∑ i, L i) / 2) := by
    let a := (A + D) * B^j * ((p : ℝ) + (M : ℝ) * j)^(2*j)
    have hb (d : Fin p → ℕ) : |profileCoefficient P 0 (List.ofFn d) j| ≤
        a * (1 + ∑ i, (d i : ℝ))^(2*j) := by
      refine (hCoeff j (List.ofFn d) (by simpa using hp) 0 ⟨le_rfl, y₀_pos.le⟩).trans ?_
      have hA' : A ≤ A + D := by linarith
      have hB' : B₁^j ≤ B^j := pow_le_pow_left₀ hB₁.le hB₁B _
      refine (mul_le_mul (mul_le_mul hA' hB' (by positivity) (by positivity))
        (hW M₁ p j (le_max_left _ _) hp d) (by unfold profileOrderWeight; positivity)
        (by positivity)).trans_eq ?_
      unfold a
      rw [mul_pow]
      ring
    obtain ⟨hs, ht⟩ := boundaryDegreeWeight_tsum_abs_polynomial_le p (2*j) L hL _ a (by positivity) hb
    refine ⟨hs, ht.trans_eq ?_⟩
    unfold a C
    ring
  refine ⟨C, B, M, by positivity, by positivity, hM₁.trans (le_max_left _ _), hCoefficient, ?_⟩
  intro g p hg hp L hL J hJ
  have hh : 1 ≤ complexity g p := by unfold Stable complexity at *; omega
  have hh0 : 0 < (complexity g p : ℝ) := by exact_mod_cast (show 0 < complexity g p by omega)
  let f (d : Fin p → ℕ) := profile P g (List.ofFn d) 0 -
    ∑ j ∈ range J, profileCoefficient P 0 (List.ofFn d) j / (complexity g p : ℝ)^j
  let a := (A + D) * B^J * ((p : ℝ) + (M : ℝ) * J)^(2*J) / (complexity g p : ℝ)^J
  have hb (d : Fin p → ℕ) : |f d| ≤ a * (1 + ∑ i, (d i : ℝ))^(2*J) := by
    have h := hRem g (List.ofFn d) (by simpa using hp) (by simpa using hg)
      (by simpa using hh) J hJ 0 ⟨le_rfl, y₀_pos.le⟩
    simp only [List.length_ofFn] at h
    refine h.trans ?_
    have hA' : D ≤ A + D := by linarith
    have hB' : B₂^J ≤ B^J := pow_le_pow_left₀ hB₂.le hB₂B _
    have hm := mul_le_mul (mul_le_mul hA' hB' (by positivity) (by positivity))
      (hW M₂ p J (le_max_right _ _) hp d)
      (by unfold profileOrderWeight; positivity) (by positivity)
    refine (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (complexity g p : ℝ)^J)).trans_eq ?_
    unfold a
    rw [mul_pow]
    ring
  obtain ⟨hs, ht⟩ := boundaryDegreeWeight_tsum_abs_polynomial_le p (2*J) L hL f a (by positivity) hb
  have hsumm (j : ℕ) : Summable (fun d : Fin p → ℕ =>
      (profileCoefficient P 0 (List.ofFn d) j / (complexity g p : ℝ)^j) *
        boundaryDegreeWeight p L d) := by
    have h := (hCoefficient p hp L hL j).1.div_const ((complexity g p : ℝ)^j)
    apply h.congr
    intro d
    ring
  have h1 : (∑' d : Fin p → ℕ, f d * boundaryDegreeWeight p L d) =
      wpVolume G g p L / cuspVolume G g p -
        ∑ j ∈ range J, physicalBoundaryProfileCoefficient P p L j / (complexity g p : ℝ)^j := by
    have hsum := summable_sum (s := range J) fun j _ => hsumm j
    have he (d : Fin p → ℕ) : f d * boundaryDegreeWeight p L d =
        profile P g (List.ofFn d) 0 * boundaryDegreeWeight p L d -
          ∑ j ∈ range J, (profileCoefficient P 0 (List.ofFn d) j / (complexity g p : ℝ)^j) *
            boundaryDegreeWeight p L d := by unfold f; rw [sub_mul, sum_mul]
    have hprof := hs.add hsum |>.congr (fun d => by rw [he, sub_add_cancel])
    simp_rw [he]
    rw [hprof.tsum_sub hsum, Summable.tsum_finsetSum (fun j _ => hsumm j),
      ← boundaryVolumeModel_div_eq_profile_tsum,
      Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hg hL,
      Geometry.cuspVolume_eq_volumeModel P G _ _ hg]
    congr 1
    apply sum_congr rfl
    intro j _
    unfold physicalBoundaryProfileCoefficient
    rw [← tsum_div_const]
    apply tsum_congr
    intro d
    ring
  rw [h1] at ht
  refine ht.trans_eq ?_
  unfold a C
  ring

end WP
