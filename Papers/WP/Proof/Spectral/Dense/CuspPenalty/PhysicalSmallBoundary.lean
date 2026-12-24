import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedPenaltySectorBound
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SmallBoundaryWeighted

/-! All four rows of the original small-boundary sector (R.15), for
the actual marked unordered WP counts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry OrderedRootedAllocations

universe u v z w₁
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w₁} G} (T : MulticurveTopology.{u,v,w₁,z} G H)

abbrev SmallBoundaryRows {w : ℕ} (l : ℕ) (p : Fin w → ℕ) : Prop :=
  (l=0 ∧ (∑ i,p i)=1 ∧ w=1) ∨ (l=1 ∧ (∑ i,p i)=1 ∧ w=1) ∨
    (l=0 ∧ (∑ i,p i)=2 ∧ w=1) ∨ (l=0 ∧ (∑ i,p i)=2 ∧ w=2)

private theorem small_boundary_degrees_unique {l w : ℕ} (p p' : Fin w → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hp' : ∀ i, 1 ≤ p' i) (hS : (∑ i,p i) = ∑ i,p' i)
    (hs : SmallBoundaryRows l p) : p=p' := by
  have hc : w=1 ∨ (w=2 ∧ (∑ i,p i)=2) := by
    rcases hs with h|h|h|h
    · exact Or.inl h.2.2
    · exact Or.inl h.2.2
    · exact Or.inl h.2.2
    · exact Or.inr ⟨h.2.2,h.2.1⟩
  rcases hc with h|⟨h,ht⟩
  · subst w
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    simpa only [Fin.sum_univ_one] using hS
  · subst w
    have hh₁ := hp 0
    have hh₂ := hp 1
    have hh₃ := hp' 0
    have hh₄ := hp' 1
    simp only [Fin.sum_univ_two] at ht hS
    funext i
    fin_cases i
    · change p 0=p' 0
      omega
    · change p 1=p' 1
      omega

private theorem small_boundary_sector_volume_eq {g n h l w : ℕ} (p : Fin w → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hs : SmallBoundaryRows l p) (θ : ℝ) :
    orderedPenaltySectorVolume G g n (l+∑ i,p i) h l 0 w θ =
      orderedSmallBoundaryGenusVolume G g n h l w p θ := by
  let r := l+∑ i,p i
  let P₀ : Fin w → Fin (r+1) := fun i => ⟨p i,by
    have hi := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (f:=p)
    dsimp only [r]
    omega⟩
  unfold orderedPenaltySectorVolume orderedSmallBoundaryGenusVolume
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_eq_single P₀]
  · have hP₀ : (fun i => (P₀ i).val) = p := rfl
    rw [hP₀]
    simp [AllowedShape,hp]
  · intro v _ hv
    apply ite_eq_right
    intro hc
    let p' : Fin w → ℕ := fun i => (v i).val
    have he := hc.2.2
    simp only [mul_zero,add_zero] at he
    have hS : (∑ i,p i) = ∑ i,p' i := by
      change l+∑ i,p' i=l+∑ i,p i at he
      omega
    have hEq := small_boundary_degrees_unique p p' hp (fun i => (hc.1 i).1) hS hs
    apply hv
    funext i
    apply Fin.ext
    exact congrFun hEq.symm i
  · simp

/-- The actual weighted WP count, with the central cusp truncation and the
original total-length test, in each of the four rows of (R.15). -/
theorem actual_physical_small_boundary_weighted_row
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ,
      ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n → ∀ l w : ℕ, ∀ p : Fin w → ℕ,
        (∀ i, 1 ≤ p i) → SmallBoundaryRows l p →
        ∀ u ∈ Icc (0:ℝ) 1, ∀ θ ∈ Icc (0:ℝ) 1,
        (∑ h ∈ Finset.Icc 1 (if (∑ i,p i)=1 then g-1 else g-2),
          ∫⁻ X, unorderedPenaltySectorCount T (r:=l+∑ i,p i) h l 0 w θ
            (4*Real.pi*u*((2*h+(l+∑ i,p i)-2:ℕ):ℝ)) X ∂wpProbability G g n) ≤
          ENNReal.ofReal (C*u^2/Real.sqrt (n:ℝ)) := by
  obtain ⟨C,K,hC,hK,g₀,hNum⟩ := actual_ordered_small_boundary_weighted_row G
  refine ⟨C,K,hC,hK,max 3 g₀,?_⟩
  intro g n hg hn l w p hp rows u hu θ hθ
  have hg₃ : 3 ≤ g := (le_max_left _ _).trans hg
  have hg₀ : g₀ ≤ g := (le_max_right _ _).trans hg
  have hn₁ : 1 ≤ n := by
    have hp' : 0 < K*(g:ℝ) := mul_pos hK (by positivity)
    exact Nat.pos_of_ne_zero (by intro hz; rw [hz,Nat.cast_zero] at hn; exact hp'.not_ge hn)
  have hst : Stable g n := by unfold Stable; omega
  have h11 : (g,n) ≠ (1,1) := by intro he; have hh := congrArg Prod.fst he; omega
  have h20 : (g,n) ≠ (2,0) := by intro he; have hh := congrArg Prod.fst he; omega
  have huZ : 0 ≤ u := hu.1
  let r := l+∑ i,p i
  have hr : 1 ≤ r := by
    dsimp only [r]
    rcases rows with h|h|h|h <;> omega
  let S := Finset.Icc 1 (if (∑ i,p i)=1 then g-1 else g-2)
  let W (h : ℕ) := penaltyLengthFactor r (2*h+r-2) u *
    orderedSmallBoundaryGenusVolume G g n h l w p θ
  have hW (h : ℕ) : 0 ≤ W h := by
    unfold W
    rw [← small_boundary_sector_volume_eq p hp rows θ]
    exact mul_nonneg (by unfold penaltyLengthFactor; positivity)
      (ordered_penalty_sector_volume_nonneg g n r h l 0 w θ hst hn₁ hr)
  calc
    _ ≤ ∑ h ∈ S, ENNReal.ofReal (W h) := by
      apply Finset.sum_le_sum
      intro h _
      unfold W
      rw [← small_boundary_sector_volume_eq p hp rows θ]
      exact unordered_penalty_sector_upper T RG MI hst hn₁ h11 h20 hr θ _ (by positivity)
    _ = ENNReal.ofReal (∑ h ∈ S, W h) :=
      (ENNReal.ofReal_sum_of_nonneg (fun h _ => hW h)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hNum g n hg₀ hn l w p hp rows u hu θ hθ)

end WP.V5.DenseGeometry
