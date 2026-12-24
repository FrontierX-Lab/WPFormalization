import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedPenaltySectorBound
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.NoComplementWeighted

/-! The actual w=0 sector, including all labelled centres and all planar
one- and two-boundary complementary branches of (R.16). -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry
open OrderedRootedAllocations

universe u v z w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

private theorem no_complement_sector_volume_eq (g n l v₀ : ℕ) (hv : v₀ ≤ g) (θ : ℝ) :
    orderedPenaltySectorVolume G g n (l+2*v₀) (g-v₀) l v₀ 0 θ =
      actualOrderedPenaltyZeroVolumeFactor P G g n (g-v₀) l v₀ 0 Fin.elim0 Fin.elim0 θ := by
  let r := l+2*v₀
  let h := g-v₀
  unfold orderedPenaltySectorVolume
  rw [Fintype.sum_unique, Fintype.sum_unique]
  have he : g+l+v₀ = h+r := by dsimp [h,r]; omega
  have hc : AllowedShape g r h l v₀ 0 Fin.elim0 Fin.elim0 := by
    simp [AllowedShape, Finset.univ_eq_empty, he, r, h]
  have hD (k : ℕ) (f : Fin 0 → Fin k) : (fun j => (f j).val) = (Fin.elim0 : Fin 0 → ℕ) :=
    Subsingleton.elim _ _
  simp only [hD]
  rw [ite_eq_left (show AllowedShape g r h l v₀ 0 Fin.elim0 Fin.elim0 from hc)]

/-- The full unordered physical w=0 term of (R.16). Uniformity in the
cutoff L retains every allowed number of planar one-boundary branches. -/
theorem actual_physical_no_complement_weighted_sum
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T) :
    ∃ C K u₀ : ℝ, 0 < C ∧ 0 < K ∧ 0 < u₀ ∧ ∃ g₀ : ℕ,
      ∀ g n L : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n → ∀ u ∈ Icc (0:ℝ) u₀, ∀ θ ∈ Icc (0:ℝ) 1,
      (∑ l ∈ Finset.range (L+1), ∑ v₀ ∈ Finset.range (g+1),
        if 0 < l+2*v₀ then
          ∫⁻ X, unorderedPenaltySectorCount T (r:=l+2*v₀) (g-v₀) l v₀ 0 θ
            (4*Real.pi*u*((2*g-2+l:ℕ):ℝ)) X ∂wpProbability G g n
        else 0) ≤ ENNReal.ofReal (C*u^2/Real.sqrt (n:ℝ)) := by
  obtain ⟨C,K,u₀,hC,hK,hu₀,g₀,hNum⟩ := actual_ordered_no_complement_weighted_sum G
  refine ⟨C,K,u₀,hC,hK,hu₀,max 3 g₀,?_⟩
  intro g n L hg hn u hu θ hθ
  have hg₃ : 3 ≤ g := (le_max_left _ _).trans hg
  have hg₀ : g₀ ≤ g := (le_max_right _ _).trans hg
  have hn₁ : 1 ≤ n := by
    have hp : 0 < K*(g:ℝ) := mul_pos hK (by positivity)
    exact Nat.pos_of_ne_zero (by intro hz; rw [hz,Nat.cast_zero] at hn; exact hp.not_ge hn)
  have hst : Stable g n := by unfold Stable; omega
  have h11 : (g,n) ≠ (1,1) := by intro he; have hh := congrArg Prod.fst he; omega
  have h20 : (g,n) ≠ (2,0) := by intro he; have hh := congrArg Prod.fst he; omega
  have huZ : 0 ≤ u := hu.1
  let B (l v₀ : ℕ) :=
    if 0 < l+2*v₀ then penaltyLengthFactor (l+2*v₀) (2*g-2+l) u *
      actualOrderedPenaltyZeroVolumeFactor P G g n (g-v₀) l v₀ 0 Fin.elim0 Fin.elim0 θ else 0
  have hB (l v₀ : ℕ) (hv : v₀ ∈ Finset.range (g+1)) : 0 ≤ B l v₀ := by
    have hvg : v₀ ≤ g := by have hv' := Finset.mem_range.mp hv; omega
    dsimp only [B]
    split_ifs with hr
    · rw [← no_complement_sector_volume_eq g n l v₀ hvg θ]
      exact mul_nonneg (by unfold penaltyLengthFactor; positivity)
        (ordered_penalty_sector_volume_nonneg g n (l+2*v₀) (g-v₀) l v₀ 0 θ hst hn₁ hr)
    · exact le_rfl
  calc
    _ ≤ ∑ l ∈ Finset.range (L+1), ∑ v₀ ∈ Finset.range (g+1), ENNReal.ofReal (B l v₀) := by
      apply Finset.sum_le_sum
      intro l _
      apply Finset.sum_le_sum
      intro v₀ hv
      have hvg : v₀ ≤ g := by have hv' := Finset.mem_range.mp hv; omega
      dsimp only [B]
      split_ifs with hr
      · rw [← no_complement_sector_volume_eq g n l v₀ hvg θ]
        exact unordered_penalty_sector_upper T RG MI hst hn₁ h11 h20 hr θ _ (by positivity)
      · simp
    _ = ENNReal.ofReal (∑ l ∈ Finset.range (L+1), ∑ v₀ ∈ Finset.range (g+1), B l v₀) := by
      symm
      rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => Finset.sum_nonneg (hB l))]
      apply Finset.sum_congr rfl
      intro l _
      exact ENNReal.ofReal_sum_of_nonneg (hB l)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hNum g n L hg₀ hn u hu θ hθ)

end WP.V5.DenseGeometry
