import Papers.WP.Proof.Spectral.Dense.CuspPenalty.LargeBoundarySectorSum
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.DenseParentScale

/-! The actual expected count of the large-boundary part of Appendix R.
Every proper marked region has its original cutoff, cusp labels and
physical WP measure. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry

universe u v z w₁
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w₁} G} (T : MulticurveTopology.{u,v,w₁,z} G H)

/-- The actual rank-at-least-three positive-complement contribution at
the printed parent standard deviation, before replacing it by a scale
equivalent up to a uniform constant. -/
theorem actual_physical_large_boundary_parent_sigma_sum
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T) :
    ∃ C K u₀ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < u₀ ∧ ∃ g₀ : ℕ,
      ∀ g n R H : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n → ∀ u ∈ Icc (0:ℝ) u₀, ∀ θ ∈ Icc (0:ℝ) 1,
      (∑ r ∈ Finset.Icc 3 R, ∑ h ∈ Finset.range (H+1),
        ∑ l ∈ Finset.range (r+1), ∑ v₀ ∈ Finset.range (r+1), ∑ w ∈ Finset.Icc 1 r,
          if 1 ≤ complexity h r then
            ∫⁻ X, unorderedPenaltySectorCount T (r:=r) h l v₀ w θ
              (4*Real.pi*u*(complexity h r:ℝ)) X ∂wpProbability G g n
          else 0) ≤ ENNReal.ofReal (C*(n:ℝ)*parentSigma g n*u^6) := by
  obtain ⟨C,K₁,u₀,hC,hK₁,hu₀,g₀,hNum⟩ := actual_large_boundary_weighted_sum G
  refine ⟨C,K₁,u₀,hC,hK₁,hu₀,max 3 g₀,?_⟩
  intro g n R H hg hn u hu θ hθ
  have hg₃ : 3 ≤ g := (le_max_left _ _).trans hg
  have hst : Stable g n := by unfold Stable; omega
  have hNg : (g:ℝ) ≤ n := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hK₁ (Nat.cast_nonneg g)).trans hn
  have hn₁ : 1 ≤ n := by
    have hN : g ≤ n := by exact_mod_cast hNg
    omega
  have h11 : (g,n) ≠ (1,1) := by intro he; have hh := congrArg Prod.fst he; omega
  have h20 : (g,n) ≠ (2,0) := by intro he; have hh := congrArg Prod.fst he; omega
  have huZ : 0 ≤ u := hu.1
  let W (r h l v₀ w : ℕ) := largeBoundaryWeight G g n r h l v₀ w u θ
  have hW (r h l v₀ w : ℕ) (hr : r ∈ Finset.Icc 3 R) : 0 ≤ W r h l v₀ w := by
    have hr₁ := (Finset.mem_Icc.mp hr).1
    unfold W largeBoundaryWeight
    split_ifs
    · exact mul_nonneg (by unfold penaltyLengthFactor; positivity)
        (ordered_penalty_sector_volume_nonneg g n r h l v₀ w θ hst hn₁ (by omega))
    · exact le_rfl
  calc
    _ ≤ ∑ r ∈ Finset.Icc 3 R, ∑ h ∈ Finset.range (H+1),
        ∑ l ∈ Finset.range (r+1), ∑ v₀ ∈ Finset.range (r+1), ∑ w ∈ Finset.Icc 1 r,
          ENNReal.ofReal (W r h l v₀ w) := by
      apply Finset.sum_le_sum
      intro r hr
      have hr₁ := (Finset.mem_Icc.mp hr).1
      apply Finset.sum_le_sum
      intro h _
      apply Finset.sum_le_sum
      intro l _
      apply Finset.sum_le_sum
      intro v₀ _
      apply Finset.sum_le_sum
      intro w _
      unfold W largeBoundaryWeight
      split_ifs
      · exact unordered_penalty_sector_upper T RG MI hst hn₁ h11 h20 (by omega) θ _ (by positivity)
      · simp
    _ = ENNReal.ofReal (∑ r ∈ Finset.Icc 3 R, ∑ h ∈ Finset.range (H+1),
        ∑ l ∈ Finset.range (r+1), ∑ v₀ ∈ Finset.range (r+1), ∑ w ∈ Finset.Icc 1 r,
          W r h l v₀ w) := by
      symm
      rw [ENNReal.ofReal_sum_of_nonneg (fun r hr =>
        Finset.sum_nonneg (fun h _ => Finset.sum_nonneg (fun l _ =>
          Finset.sum_nonneg (fun v₀ _ => Finset.sum_nonneg (fun w _ => hW r h l v₀ w hr)))))]
      apply Finset.sum_congr rfl
      intro r hr
      rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => Finset.sum_nonneg (fun l _ =>
        Finset.sum_nonneg (fun v₀ _ => Finset.sum_nonneg (fun w _ => hW r h l v₀ w hr))))]
      apply Finset.sum_congr rfl
      intro h _
      rw [ENNReal.ofReal_sum_of_nonneg (fun l _ =>
        Finset.sum_nonneg (fun v₀ _ => Finset.sum_nonneg (fun w _ => hW r h l v₀ w hr)))]
      apply Finset.sum_congr rfl
      intro l _
      rw [ENNReal.ofReal_sum_of_nonneg (fun v₀ _ => Finset.sum_nonneg (fun w _ => hW r h l v₀ w hr))]
      apply Finset.sum_congr rfl
      intro v₀ _
      exact ENNReal.ofReal_sum_of_nonneg (fun w _ => hW r h l v₀ w hr)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact hNum g n R H ((le_max_right _ _).trans hg) hn u hu θ hθ

/-- All physical positive-complement sectors with r≥3 satisfy the
source bound C n² u⁶/√g, uniformly before both finite cutoffs. -/
theorem actual_physical_large_boundary_weighted_sum
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T) :
    ∃ C K u₀ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < u₀ ∧ ∃ g₀ : ℕ,
      ∀ g n R H : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n → ∀ u ∈ Icc (0:ℝ) u₀, ∀ θ ∈ Icc (0:ℝ) 1,
      (∑ r ∈ Finset.Icc 3 R, ∑ h ∈ Finset.range (H+1),
        ∑ l ∈ Finset.range (r+1), ∑ v₀ ∈ Finset.range (r+1), ∑ w ∈ Finset.Icc 1 r,
          if 1 ≤ complexity h r then
            ∫⁻ X, unorderedPenaltySectorCount T (r:=r) h l v₀ w θ
              (4*Real.pi*u*(complexity h r:ℝ)) X ∂wpProbability G g n
          else 0) ≤ ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ))*u^6) := by
  obtain ⟨C,K₁,u₀,hC,hK₁,hu₀,g₀,hCount⟩ :=
    actual_physical_large_boundary_parent_sigma_sum T RG MI
  obtain ⟨K₂,hK₂,hSig⟩ := dense_parent_sigma_upper
  refine ⟨2*C,max K₁ K₂,u₀,by positivity,hK₁.trans (le_max_left _ _),hu₀,max 3 g₀,?_⟩
  intro g n R H hg hn u hu θ hθ
  have hK (k : ℝ) (hk : k ≤ max K₁ K₂) : k*(g:ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg g)).trans hn
  apply (hCount g n R H ((le_max_right _ _).trans hg) (hK _ (le_max_left _ _)) u hu θ hθ).trans
  apply ENNReal.ofReal_le_ofReal
  have hg₃ : 3 ≤ g := (le_max_left _ _).trans hg
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hSig g n (by omega) (hK _ (le_max_right _ _))) (by positivity))
    (pow_nonneg hu.1 _)).trans_eq (by ring)

end WP.V5.DenseGeometry
