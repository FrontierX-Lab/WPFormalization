import Papers.WP.Proof.Coefficients.V5ClassifiedCoefficient.CoefficientTransfer
import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.GraphProfile

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ClassifiedCoefficient
open Set WP.External WP.RandomGeometry WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

/-- A computed finite threshold, containing exactly the two previously proved
normal source genus ranges. No asymptotic estimate is data of this definition. -/
def graphGenusThreshold (h₀ k σ u v w c : ℕ) : ℕ :=
  let d := fixedGraphGenusDeficit h₀ k σ (u+v+w) c
  max (2*d+(u+v+w)+16) (2*d+3*w+2)

theorem classified_coefficient_fixed_profile_nonempty (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (h₀ k σ u₀ v₀ w c : ℕ) (p : Fin w → ℕ)
    (hc : c = 1 ∨ c = 2) (hw : 1 ≤ w) (hp : ∀ i, 1 ≤ p i)
    (hslots : (∑ i, p i)+u₀+2*v₀+2*σ = k)
    (hconnected : u₀+v₀+w+c ≤ k-σ+1) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ K M : ℝ, 0 < K ∧ 0 < M ∧ ∀ (g n a₀ : ℕ),
      graphGenusThreshold h₀ k σ u₀ v₀ w c ≤ g → a₀ ≤ n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      ∀ (Lc : ∀ i, Fin (capDegrees u₀ v₀ i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
      (∀ i t, Lc i t ∈ Icc (0 : ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0 : ℝ) L₀) →
      let x := primitiveSaddleX g n
      x ∈ Ioo (0 : ℝ) xCritical ∧
        PowerSeries.coeff (n-a₀) (classifiedGraphSeries P G (u₀+v₀) w
          (g-fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c) (capDegrees u₀ v₀) p Lc Ls) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) ≤
              K * x^((a₀ : ℤ)-1) * patternScale h₀ k σ u₀ v₀ w c g x := by
  obtain ⟨C,M,hC,hM,htransfer⟩ := classified_parent_coefficient_transfer P G (u₀+v₀) w
    (capDegrees u₀ v₀) p (capDegrees_positive u₀ v₀) hp L₀ hL₀
  obtain ⟨B,hB,hvalue⟩ := actual_graph_value_fixed_profile P G h₀ k σ u₀ v₀ w c p
    hc hw hp hslots hconnected L₀ hL₀
  refine ⟨C*B,M,mul_pos hC hB,hM,?_⟩
  intro g n a₀ hg ha₀ hsize Lc Ls hLc hLs
  let d := fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c
  have hgT : 2*d+((u₀+v₀)+w)+16 ≤ g := (le_max_left _ _).trans hg
  have hgV : 2*d+3*w+2 ≤ g := (le_max_right _ _).trans hg
  have ht := htransfer g d a₀ n Lc Ls hLc hLs hgT ha₀ hsize
  have hv := hvalue g hgV Lc Ls hLc hLs (primitiveSaddleX g n) ⟨ht.1.1.le,ht.1.2⟩
  refine ⟨ht.1,?_⟩
  calc
    _ ≤ C * (primitiveSaddleX g n)^((a₀ : ℤ)-1) *
      (classifiedGraphValue P G (u₀+v₀) w (g-d) (capDegrees u₀ v₀) p Lc Ls
        (primitiveSaddleX g n) / markedF P g 1 (primitiveSaddleX g n)) := ht.2
    _ ≤ C * (primitiveSaddleX g n)^((a₀ : ℤ)-1) *
      (B * patternScale h₀ k σ u₀ v₀ w c g (primitiveSaddleX g n)) :=
        mul_le_mul_of_nonneg_left hv.2 (mul_nonneg hC.le (zpow_nonneg ht.1.1.le _))
    _ = _ := by ring

/-- Full source classification, including graphs with no stable exterior
vertex. Their actual coefficient numerator is zero for the computed large
source genus; this case is proved instead of excluded by a new hypothesis. -/
theorem classified_coefficient_fixed_profile (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (h₀ k σ u₀ v₀ w c : ℕ) (p : Fin w → ℕ)
    (hc : c = 1 ∨ c = 2) (hp : ∀ i, 1 ≤ p i)
    (hslots : (∑ i, p i)+u₀+2*v₀+2*σ = k)
    (hconnected : u₀+v₀+w+c ≤ k-σ+1) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ K M : ℝ, 0 < K ∧ 0 < M ∧ ∀ (g n a₀ : ℕ),
      graphGenusThreshold h₀ k σ u₀ v₀ w c ≤ g → a₀ ≤ n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      ∀ (Lc : ∀ i, Fin (capDegrees u₀ v₀ i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
      (∀ i t, Lc i t ∈ Icc (0 : ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0 : ℝ) L₀) →
      let x := primitiveSaddleX g n
      x ∈ Ioo (0 : ℝ) xCritical ∧
        PowerSeries.coeff (n-a₀) (classifiedGraphSeries P G (u₀+v₀) w
          (g-fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c) (capDegrees u₀ v₀) p Lc Ls) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) ≤
              K * x^((a₀ : ℤ)-1) * patternScale h₀ k σ u₀ v₀ w c g x := by
  by_cases hw : 1 ≤ w
  · exact classified_coefficient_fixed_profile_nonempty P G h₀ k σ u₀ v₀ w c p hc hw hp
      hslots hconnected L₀ hL₀
  · have hw0 : w = 0 := by omega
    subst w
    refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro g n a₀ hg _ha₀ hsize Lc Ls _hLc _hLs
    let d := fixedGraphGenusDeficit h₀ k σ (u₀+v₀+0) c
    have hgT : 2*d+(u₀+v₀+0)+16 ≤ g := (le_max_left _ _).trans hg
    have hg1 : 1 ≤ g := by omega
    have hN : 0 < g-d := by omega
    have hn1 : (1 : ℝ) ≤ ((n-1 : ℕ) : ℝ) := hsize.trans (min_le_right _ _)
    have hn : 2 ≤ n := by
      have h : 1 ≤ n-1 := by exact_mod_cast hn1
      omega
    have hx := literal_parent_saddle_spec g n hg1 hn
    refine ⟨hx.1,?_⟩
    rw [classified_graph_series_zero_no_stable P G (u₀+v₀) (g-d) hN (capDegrees u₀ v₀) p Lc Ls]
    simpa only [map_zero,zero_div,one_mul] using
      mul_nonneg (zpow_nonneg hx.1.1.le ((a₀ : ℤ)-1))
      (patternScale_pos h₀ k σ u₀ v₀ 0 c g hg1 (primitiveSaddleX g n) ⟨hx.1.1.le,hx.1.2⟩).le

end WP.V5.Stage1.ClassifiedCoefficient
