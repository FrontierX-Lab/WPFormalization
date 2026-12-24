import Papers.WP.Proof.Spectral.Huang.LeadingVolume.BoundaryProfileExpansion
import Papers.WP.Proof.Marked.LinearBoundarySecondOrder

/-! The sharp order-two profile error transfers to the actual boundary volume
with the exact physical exponential factor and no bound on the lengths. -/

noncomputable section
universe u v
namespace WP
open Set Finset WP.External HigherOrder

set_option maxHeartbeats 800000 in
-- Both boundary-series moments are compared with the actual volume ratio.
theorem actual_boundary_profile_linear_second_order {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 0 < C ∧
      (∀ p : ℕ, ∀ L : Fin p → ℝ, (∀ i, 0 ≤ L i) →
        |physicalBoundaryProfileCoefficient P p L 1| ≤
          C*((p:ℝ)+2)*(1+∑ i,L i)^2*Real.exp ((∑ i,L i)/2)) ∧
      ∀ g p : ℕ, 2 ≤ g → 1 ≤ p → (p:ℝ)+2 ≤ η*(complexity g p:ℝ) →
        ∀ L : Fin p → ℝ, (∀ i, 0 ≤ L i) →
          |wpVolume G g p L / cuspVolume G g p -
            (physicalBoundaryProfileCoefficient P p L 0 +
             physicalBoundaryProfileCoefficient P p L 1 / (complexity g p:ℝ))| ≤
            C*((p:ℝ)+2)^2*(1+∑ i,L i)^4/(complexity g p:ℝ)^2 *
              Real.exp ((∑ i,L i)/2) := by
  obtain ⟨η,D,hη,hηq,hD,hProfile⟩ := profile_linear_markings_second_order P
  obtain ⟨B,hB,hDegree⟩ := degreeCorrection_linear_markings
  let C := Real.exp 2 * (2*B+24*D)
  have hC : 0 < C := by unfold C; positivity
  have hB' : B*(Real.exp 2*2) ≤ C := by
    unfold C
    nlinarith only [mul_nonneg (Real.exp_pos 2).le hD.le]
  have hD' : D*(Real.exp 2*24) ≤ C := by
    unfold C
    nlinarith only [mul_nonneg (Real.exp_pos 2).le hB.le]
  have hz : (0:ℝ) ∈ Icc 0 y₀ := ⟨le_rfl,y₀_pos.le⟩
  let a (p : ℕ) (d : Fin p → ℕ) := profileCoefficient P 0 (List.ofFn d) 1
  have hA (p : ℕ) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
      Summable (fun d : Fin p → ℕ => a p d * boundaryDegreeWeight p L d) ∧
      |physicalBoundaryProfileCoefficient P p L 1| ≤
        C*((p:ℝ)+2)*(1+∑ i,L i)^2*Real.exp ((∑ i,L i)/2) := by
    have hpoint (d : Fin p → ℕ) : |a p d| ≤
        B*((p:ℝ)+2)*(1+∑ i,(d i:ℝ))^2 := by
      unfold a
      rw [profileCoefficient_one P 0 hz, abs_neg]
      have he := hDegree (List.ofFn d) 0 hz
      rw [List.length_ofFn, List.sum_ofFn, Nat.cast_sum] at he
      rw [add_comm 1 (∑ i,(d i:ℝ))]
      exact he
    obtain ⟨hs, ht⟩ := boundaryDegreeWeight_tsum_abs_polynomial_le p 2 L hL (a p)
      (B*((p:ℝ)+2)) (by positivity) hpoint
    refine ⟨hs,ht.trans ?_⟩
    norm_num only [show (2:ℕ).factorial = 2 by decide, Nat.cast_ofNat]
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' (by positivity : 0 ≤ (p:ℝ)+2))
        (sq_nonneg (1+∑ i,L i))) (Real.exp_pos ((∑ i,L i)/2)).le
    convert hu using 1
    ring
  refine ⟨η,C,hη,hηq,hC,fun p L hL => (hA p L hL).2,?_⟩
  intro g p hg hp hWin L hL
  let h : ℝ := complexity g p
  let f (d : Fin p → ℕ) := profile P g (List.ofFn d) 0 - (1+a p d/h)
  have hStable : Stable g p := by unfold Stable; omega
  have hpoint (d : Fin p → ℕ) : |f d| ≤ D*((p:ℝ)+2)^2/h^2 * (1+∑ i,(d i:ℝ))^4 := by
    have he := hProfile g p hg hp hWin (List.ofFn d) List.length_ofFn 0 hz
    unfold f a
    rw [profileCoefficient_one P 0 hz, neg_div, ← sub_eq_add_neg]
    rw [List.sum_ofFn, Nat.cast_sum] at he
    convert he using 1
    ring
  obtain ⟨hs, ht⟩ := boundaryDegreeWeight_tsum_abs_polynomial_le p 4 L hL f
    (D*((p:ℝ)+2)^2/h^2) (by positivity) hpoint
  let w := boundaryDegreeWeight p L
  have hw := boundaryDegreeWeight_summable p L
  have ha := ((hA p L hL).1.div_const h).congr (g := fun d => (a p d/h)*w d)
    (fun d => by unfold w; ring)
  have hBase := hw.add ha
  have he (d : Fin p → ℕ) : f d*w d =
      profile P g (List.ofFn d) 0*w d - (w d + (a p d/h)*w d) := by unfold f; ring
  have hProf := (hs.add hBase).congr (fun d => by rw [he,sub_add_cancel])
  have hActual : ∑' d : Fin p → ℕ, f d*w d =
      wpVolume G g p L / cuspVolume G g p -
        (physicalBoundaryProfileCoefficient P p L 0 +
          physicalBoundaryProfileCoefficient P p L 1/h) := by
    simp_rw [he]
    rw [hProf.tsum_sub hBase, hw.tsum_add ha, ← boundaryVolumeModel_div_eq_profile_tsum,
      Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hStable hL,
      Geometry.cuspVolume_eq_volumeModel P G _ _ hStable, boundaryDegreeWeight_tsum,
      physicalBoundaryProfileCoefficient_zero]
    congr 2
    unfold physicalBoundaryProfileCoefficient
    rw [← tsum_div_const]
    apply tsum_congr
    intro d
    unfold a w
    ring
  rw [hActual] at ht
  refine ht.trans ?_
  norm_num only [show (4:ℕ).factorial = 24 by decide, Nat.cast_ofNat]
  have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD' (sq_nonneg ((p:ℝ)+2)))
      (by positivity : 0 ≤ (1+∑ i,L i)^4)) (sq_nonneg h)) (Real.exp_pos ((∑ i,L i)/2)).le
  convert hh using 1
  ring

end WP
