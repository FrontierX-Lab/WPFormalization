import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalCheapCuts
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalSmallBoundary
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalNoComplement
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalLargeBoundary

/-! The three actual finite count functions in the Appendix R union
bound. Every term uses the same physical WP cut and root. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry
universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ}

def largePhysicalPenaltyCount (R H : ℕ) (u θ : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ r ∈ Finset.Icc 3 R, ∑ h ∈ Finset.range (H+1),
    ∑ l ∈ Finset.range (r+1), ∑ v₀ ∈ Finset.range (r+1), ∑ w₀ ∈ Finset.Icc 1 r,
      if 1 ≤ complexity h r then unorderedPenaltySectorCount T (r:=r) h l v₀ w₀ θ
        (4*Real.pi*u*(complexity h r:ℝ)) X
      else 0

def smallPhysicalPenaltyRowCount (r l w₀ B : ℕ) (u θ : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ h ∈ Finset.Icc 1 B, unorderedPenaltySectorCount T (r:=r) h l 0 w₀ θ
    (4*Real.pi*u*((2*h+r-2:ℕ):ℝ)) X

def noComplementPhysicalPenaltyCount (R : ℕ) (u θ : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ l ∈ Finset.range (R+1), ∑ v₀ ∈ Finset.range (g+1),
    if 0 < l+2*v₀ then unorderedPenaltySectorCount T (r:=l+2*v₀) (g-v₀) l v₀ 0 θ
      (4*Real.pi*u*((2*g-2+l:ℕ):ℝ)) X
    else 0

private theorem guarded_penalty_count_measurable
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (condition : Prop) [Decidable condition] (r h l v₀ w₀ : ℕ) (θ L : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      if condition then unorderedPenaltySectorCount T (r:=r) h l v₀ w₀ θ L X else 0) := by
  by_cases hp : condition
  · simpa only [ite_eq_left hp] using unordered_penalty_sector_count_measurable T (g:=g) (n:=n) (r:=r)
      RG MI h l v₀ w₀ θ L
  · simpa only [ite_eq_right hp] using
      (measurable_const : Measurable (fun _ : G.Moduli g n (fun _ => 0) => (0:ℝ≥0∞)))

theorem large_physical_penalty_count_measurable (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (R H : ℕ) (u θ : ℝ) :
    Measurable (largePhysicalPenaltyCount T (g:=g) (n:=n) R H u θ) := by
  unfold largePhysicalPenaltyCount
  exact Finset.measurable_sum _ (fun r _ => Finset.measurable_sum _ (fun h _ =>
    Finset.measurable_sum _ (fun l _ => Finset.measurable_sum _ (fun v₀ _ =>
      Finset.measurable_sum _ (fun w₀ _ => guarded_penalty_count_measurable T RG MI
        (1 ≤ complexity h r) r h l v₀ w₀ θ _)))))

theorem small_physical_penalty_row_count_measurable (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (r l w₀ B : ℕ) (u θ : ℝ) :
    Measurable (smallPhysicalPenaltyRowCount T (g:=g) (n:=n) r l w₀ B u θ) := by
  unfold smallPhysicalPenaltyRowCount
  exact Finset.measurable_sum _ (fun h _ =>
    unordered_penalty_sector_count_measurable T RG MI (r:=r) h l 0 w₀ θ _)

theorem no_complement_physical_penalty_count_measurable (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (R : ℕ) (u θ : ℝ) :
    Measurable (noComplementPhysicalPenaltyCount T (g:=g) (n:=n) R u θ) := by
  unfold noComplementPhysicalPenaltyCount
  exact Finset.measurable_sum _ (fun l _ => Finset.measurable_sum _ (fun v₀ _ =>
    guarded_penalty_count_measurable T RG MI (0 < l+2*v₀) (l+2*v₀) (g-v₀) l v₀ 0 θ _))

theorem large_physical_penalty_count_integral (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (R H : ℕ) (u θ : ℝ) :
    (∫⁻ X, largePhysicalPenaltyCount T (g:=g) (n:=n) R H u θ X ∂wpProbability G g n) =
      ∑ r ∈ Finset.Icc 3 R, ∑ h ∈ Finset.range (H+1),
        ∑ l ∈ Finset.range (r+1), ∑ v₀ ∈ Finset.range (r+1), ∑ w₀ ∈ Finset.Icc 1 r,
          if 1 ≤ complexity h r then
            ∫⁻ X, unorderedPenaltySectorCount T (r:=r) h l v₀ w₀ θ
              (4*Real.pi*u*(complexity h r:ℝ)) X ∂wpProbability G g n
          else 0 := by
  let f (r h l v₀ w₀ : ℕ) (X : G.Moduli g n (fun _ => 0)) :=
    if 1 ≤ complexity h r then unorderedPenaltySectorCount T (r:=r) h l v₀ w₀ θ
      (4*Real.pi*u*(complexity h r:ℝ)) X else 0
  have hF (r h l v₀ w₀ : ℕ) : Measurable (f r h l v₀ w₀) :=
    guarded_penalty_count_measurable T RG MI (1 ≤ complexity h r) r h l v₀ w₀ θ _
  change (∫⁻ X, ∑ r ∈ Finset.Icc 3 R, ∑ h ∈ Finset.range (H+1),
    ∑ l ∈ Finset.range (r+1), ∑ v₀ ∈ Finset.range (r+1), ∑ w₀ ∈ Finset.Icc 1 r,
      f r h l v₀ w₀ X ∂wpProbability G g n) = _
  rw [lintegral_finsetSum _ (fun r _ => Finset.measurable_sum _ (fun h _ =>
    Finset.measurable_sum _ (fun l _ => Finset.measurable_sum _ (fun v₀ _ =>
      Finset.measurable_sum _ (fun w₀ _ => hF r h l v₀ w₀)))))]
  apply Finset.sum_congr rfl
  intro r _
  rw [lintegral_finsetSum _ (fun h _ =>
    Finset.measurable_sum _ (fun l _ => Finset.measurable_sum _ (fun v₀ _ =>
      Finset.measurable_sum _ (fun w₀ _ => hF r h l v₀ w₀))))]
  apply Finset.sum_congr rfl
  intro h _
  rw [lintegral_finsetSum _ (fun l _ => Finset.measurable_sum _ (fun v₀ _ =>
    Finset.measurable_sum _ (fun w₀ _ => hF r h l v₀ w₀)))]
  apply Finset.sum_congr rfl
  intro l _
  rw [lintegral_finsetSum _ (fun v₀ _ => Finset.measurable_sum _ (fun w₀ _ => hF r h l v₀ w₀))]
  apply Finset.sum_congr rfl
  intro v₀ _
  rw [lintegral_finsetSum _ (fun w₀ _ => hF r h l v₀ w₀)]
  apply Finset.sum_congr rfl
  intro w₀ _
  by_cases hd : 1 ≤ complexity h r <;> simp [f,hd]

theorem small_physical_penalty_row_count_integral (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (r l w₀ B : ℕ) (u θ : ℝ) :
    (∫⁻ X, smallPhysicalPenaltyRowCount T (g:=g) (n:=n) r l w₀ B u θ X ∂wpProbability G g n) =
      ∑ h ∈ Finset.Icc 1 B,
        ∫⁻ X, unorderedPenaltySectorCount T (r:=r) h l 0 w₀ θ
          (4*Real.pi*u*((2*h+r-2:ℕ):ℝ)) X ∂wpProbability G g n := by
  unfold smallPhysicalPenaltyRowCount
  exact lintegral_finsetSum _ (fun h _ => unordered_penalty_sector_count_measurable T RG MI (r:=r)
    h l 0 w₀ θ _)

theorem no_complement_physical_penalty_count_integral (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (R : ℕ) (u θ : ℝ) :
    (∫⁻ X, noComplementPhysicalPenaltyCount T (g:=g) (n:=n) R u θ X ∂wpProbability G g n) =
      ∑ l ∈ Finset.range (R+1), ∑ v₀ ∈ Finset.range (g+1),
        if 0 < l+2*v₀ then
          ∫⁻ X, unorderedPenaltySectorCount T (r:=l+2*v₀) (g-v₀) l v₀ 0 θ
            (4*Real.pi*u*((2*g-2+l:ℕ):ℝ)) X ∂wpProbability G g n
        else 0 := by
  let f (l v₀ : ℕ) (X : G.Moduli g n (fun _ => 0)) :=
    if 0 < l+2*v₀ then unorderedPenaltySectorCount T (r:=l+2*v₀) (g-v₀) l v₀ 0 θ
      (4*Real.pi*u*((2*g-2+l:ℕ):ℝ)) X else 0
  have hF (l v₀ : ℕ) : Measurable (f l v₀) :=
    guarded_penalty_count_measurable T RG MI (0 < l+2*v₀) (l+2*v₀) (g-v₀) l v₀ 0 θ _
  change (∫⁻ X, ∑ l ∈ Finset.range (R+1), ∑ v₀ ∈ Finset.range (g+1),
    f l v₀ X ∂wpProbability G g n) = _
  rw [lintegral_finsetSum _ (fun l _ => Finset.measurable_sum _ (fun v₀ _ => hF l v₀))]
  apply Finset.sum_congr rfl
  intro l _
  rw [lintegral_finsetSum _ (fun v₀ _ => hF l v₀)]
  apply Finset.sum_congr rfl
  intro v₀ _
  by_cases hr : 0 < l+2*v₀
  · simp only [f,ite_eq_left hr]
  · simp only [f,ite_eq_right hr,lintegral_zero]

/-- The actual positive-complement sector of rank at least three has the
original expected count bound, with the exact parent standard deviation. -/
theorem actual_large_physical_penalty_count_mean_parent_sigma
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T) :
    ∃ C K u₀ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < u₀ ∧ ∃ g₀ : ℕ,
      ∀ g n R H : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n →
        ∀ u ∈ Icc (0:ℝ) u₀, ∀ θ ∈ Icc (0:ℝ) 1,
          Measurable (largePhysicalPenaltyCount T (g:=g) (n:=n) R H u θ) ∧
          (∫⁻ X, largePhysicalPenaltyCount T (g:=g) (n:=n) R H u θ X ∂wpProbability G g n)
            ≤ ENNReal.ofReal (C*(n:ℝ)*parentSigma g n*u^6) := by
  obtain ⟨C,K,u₀,hC,hK,hu₀,g₀,hCount⟩ :=
    actual_physical_large_boundary_parent_sigma_sum T RG MI
  refine ⟨C,K,u₀,hC,hK,hu₀,g₀,?_⟩
  intro g n R H hg hn u hu θ hθ
  refine ⟨large_physical_penalty_count_measurable T RG MI R H u θ,?_⟩
  rw [large_physical_penalty_count_integral T RG MI]
  exact hCount g n R H hg hn u hu θ hθ

end WP.V5.DenseGeometry
