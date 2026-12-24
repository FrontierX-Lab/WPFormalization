import Papers.WP.Proof.Coefficients.ClassifiedWeight.Identification

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ClassifiedWeight
open Set WP.External WP.RandomGeometry WP.V5.Stage1.CarrierBox
open WP.V5.Stage1.GraphLabels WP.V5.Stage1.ClassifiedCoefficient
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

/-- The actual finite graph volume weight, with every exterior cusp and genus
allocation, satisfies the literal source profile on the COMPLETE joint boundary
box. All actual carrier volumes and the fixed P/factorial factor are absorbed
in a genuinely constructed constant. Physical class integration is separate. -/
theorem actual_classified_weight_fixed_profile (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P)
    (h0 k sigma u0 v0 w c : ℕ) (p : Fin w → ℕ) (h ac kc : Fin c → ℕ)
    (hc : c=1 ∨ c=2) (hp : ∀ i, 1 ≤ p i)
    (hgenus : (∑ i, h i)=h0) (hCarrierSlots : (∑ i, kc i)=k)
    (hCarrier : ∀ i, Stable (h i) (ac i+kc i))
    (hslots : (∑ i, p i)+u0+2*v0+2*sigma=k)
    (hconnected : u0+v0+w+c ≤ k-sigma+1) (L0 : ℝ) (hL0 : 0 ≤ L0) :
    ∃ B M : ℝ, 0 < B ∧ 0 < M ∧ ∀ (g n : ℕ),
      graphGenusThreshold h0 k sigma u0 v0 w c ≤ g → (∑ i, ac i) ≤ n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      ∀ (Lc : ∀ i, Fin (capDegrees u0 v0 i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ)
        (R : ∀ i, Fin (kc i) → ℝ),
      (∀ i t, Lc i t ∈ Icc (0 : ℝ) L0) →
      (∀ i t, Ls i t ∈ Icc (0 : ℝ) L0) →
      (∀ i t, R i t ∈ Icc (0 : ℝ) L0) →
      let x := primitiveSaddleX g n
      x ∈ Ioo (0 : ℝ) xCritical ∧
        0 ≤ classifiedLabeledWeight P G h0 k sigma u0 v0 w c p h ac kc g n Lc Ls R ∧
        classifiedLabeledWeight P G h0 k sigma u0 v0 w c p h ac kc g n Lc Ls R ≤
          B*(n : ℝ)*x^(((∑ i, ac i : ℕ) : ℤ)-1)*patternScale h0 k sigma u0 v0 w c g x := by
  obtain ⟨K,M,hK,hM,hprofile⟩ := classified_coefficient_fixed_profile P G
    h0 k sigma u0 v0 w c p hc hp hslots hconnected L0 hL0
  obtain ⟨C,hC,hcarrier⟩ := normalized_carrier_box_uniform P G h ac kc hCarrier L0 hL0
  let Q : ℝ := (2*Real.pi^2)^((sigma : ℤ)-(k : ℤ))/(∏ i, ((ac i).factorial : ℝ))
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨Q*C*K,M,mul_pos (mul_pos hQ hC) hK,hM,?_⟩
  intro g n hg ha0 hsize Lc Ls R hLc hLs hR
  have hprof := hprofile g n (∑ i, ac i) hg ha0 hsize Lc Ls hLc hLs
  have hcar := hcarrier R hR
  let d := fixedGraphGenusDeficit h0 k sigma (u0+v0+w) c
  have hgT : 2*d+(u0+v0+w)+16 ≤ g := (le_max_left _ _).trans hg
  have hdg : d ≤ g := by omega
  have hg2 : 2 ≤ g := by omega
  have hnR : 0 < ((n-1 : ℕ) : ℝ) := lt_of_lt_of_le hM (hsize.trans (min_le_right _ _))
  have hn : 1 ≤ n := by
    have hnN : 0 < n-1 := by exact_mod_cast hnR
    omega
  have hParent : Stable g n := by unfold Stable; omega
  have hparent : 0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) := by
    rw [parent_coefficient_geometric P G g n hn hParent]
    exact div_pos (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn)
      (by positivity)
  have hcoef : 0 ≤ PowerSeries.coeff (n-∑ i, ac i)
      (classifiedGraphSeries P G (u0+v0) w (g-d) (capDegrees u0 v0) p Lc Ls) := by
    rw [←joined_series_identification]
    exact actual_allocated_coefficient_nonneg P G _ _ _ _
  have hratio := div_nonneg hcoef hparent.le
  have hnQ : 0 ≤ (n : ℝ)*Q := mul_nonneg (Nat.cast_nonneg n) hQ.le
  refine ⟨hprof.1,?_⟩
  rw [classified_labeled_weight_coefficient P G h0 k sigma u0 v0 w c p h ac kc
    hgenus hCarrierSlots hslots hconnected g n hn hParent ha0 hCarrier hdg Lc Ls R]
  have hfactor : (n : ℝ)*(2*Real.pi^2)^((sigma : ℤ)-(k : ℤ))/
      (∏ i, ((ac i).factorial : ℝ))=(n : ℝ)*Q := by dsimp only [Q]; ring
  rw [hfactor]
  refine ⟨mul_nonneg (mul_nonneg hnQ hcar.1) hratio,?_⟩
  calc
    _ ≤ ((n : ℝ)*Q)*C*
        (PowerSeries.coeff (n-∑ i, ac i)
          (classifiedGraphSeries P G (u0+v0) w (g-d) (capDegrees u0 v0) p Lc Ls) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcar.2 hnQ) hratio
    _ ≤ ((n : ℝ)*Q)*C*(K*(primitiveSaddleX g n)^(((∑ i, ac i : ℕ) : ℤ)-1)*
        patternScale h0 k sigma u0 v0 w c g (primitiveSaddleX g n)) :=
      mul_le_mul_of_nonneg_left hprof.2 (mul_nonneg hnQ hC.le)
    _ = _ := by ring

end WP.V5.Stage1.ClassifiedWeight
