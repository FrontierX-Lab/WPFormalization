import Papers.WP.Proof.Spectral.Dense.CuspPenalty.DipoleVolumeBound
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SmallBoundaryWeighted

/-! The actual one-complement part of the small-boundary sector (R.15). -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

private theorem one_complement_genus_volume_eq (g n h r : ℕ) (hr : 0 < r)
    (hh : h ≤ g-r) (hrg : r ≤ g) (θ : ℝ) :
    orderedSmallBoundaryGenusVolume G g n h 0 1 (fun _ => r) θ =
      actualOrderedPenaltyZeroVolumeFactor P G g n h 0 0 1 (fun _ => r)
        (fun _ => g+1-r-h) θ := by
  let q := g+1-r-h
  have hq : 1 ≤ q := by dsimp [q]; omega
  let a₀ : Fin 1 → Fin (g+1) := fun _ => ⟨q,by dsimp [q]; omega⟩
  unfold orderedSmallBoundaryGenusVolume
  rw [Finset.sum_eq_single a₀]
  · simp only [Fin.sum_univ_one,Nat.add_zero,Nat.zero_add,a₀]
    have hc : 1 ≤ complexity q r := by unfold complexity; omega
    have he : g+1=h+q+r := by dsimp [q]; omega
    rw [ite_eq_left ⟨fun _ => hc, he⟩]
  · intro b _ hb
    simp only [Fin.sum_univ_one,Nat.add_zero,Nat.zero_add]
    have he : g+1 ≠ h+(b 0).val+r := by
      intro he
      apply hb
      funext j
      have hj : j=0 := Subsingleton.elim _ _
      subst j
      apply Fin.ext
      change (b 0).val=q
      dsimp [q]
      omega
    rw [ite_eq_right (fun hg => he hg.2)]
  · simp

/-- The true small-boundary expected count in the two rows of (R.15)
having exactly one complementary vertex and no planar leaf. -/
theorem actual_one_complement_small_boundary_upper
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ, ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n →
      ∀ r : ℕ, 1 ≤ r → r ≤ 2 → ∀ u ∈ Icc (0:ℝ) 1, ∀ θ ∈ Icc (0:ℝ) 1,
      (∑ h ∈ Finset.Icc 1 (g-r),
        ∑ a ∈ Finset.range (n+1),
          if a ≤ ⌊θ*(complexity h r:ℝ)⌋₊ ∧
              Stable h (r+a) ∧ Stable (g+1-r-h) (r+(n-a)) then
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
              ∫⁻ X, unorderedMarkedDipoleCount T (r:=r) h S
                (4*Real.pi*u*((2*h+r-2:ℕ):ℝ)) X ∂wpProbability G g n
          else 0) ≤ ENNReal.ofReal (C*u^2/Real.sqrt (n:ℝ)) := by
  obtain ⟨C,K,hC,hK,g₀,h⟩ := actual_ordered_small_boundary_weighted_row G
  refine ⟨C,K,hC,hK,max 3 g₀,?_⟩
  intro g n hg hn r hr h₂ u hu θ hθ
  have hg₃ : 3 ≤ g := (le_max_left _ _).trans hg
  have hg₀ : g₀ ≤ g := (le_max_right _ _).trans hg
  have hn₁ : 1 ≤ n := by
    have hp : 0 < K*(g:ℝ) := mul_pos hK (by positivity)
    exact Nat.pos_of_ne_zero (by intro hz; rw [hz,Nat.cast_zero] at hn; exact hp.not_ge hn)
  have hst : Stable g n := by unfold Stable; omega
  have h11 : (g,n) ≠ (1,1) := by intro he; have hh := congrArg Prod.fst he; omega
  have h20 : (g,n) ≠ (2,0) := by intro he; have hh := congrArg Prod.fst he; omega
  have hu₀ : 0 ≤ u := hu.1
  let A (h : ℕ) : ℝ :=
    penaltyLengthFactor r (2*h+r-2) u *
      actualOrderedPenaltyZeroVolumeFactor P G g n h 0 0 1 (fun _ => r)
        (fun _ => g+1-r-h) θ
  have hA (h : ℕ) : 0 ≤ A h := by
    dsimp only [A]
    apply mul_nonneg (by unfold penaltyLengthFactor; positivity)
    rw [actual_ordered_penalty_dipole_volume_eq P G g n h _ r hst θ]
    apply Finset.sum_nonneg
    intro a _
    split_ifs
    · exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (volumeModel_nonneg_nonempty P h (r+a) (by omega)))
        (volumeModel_nonneg_nonempty P _ (r+(n-a)) (by omega)))
        (volumeModel_nonneg_nonempty P g n hn₁)) (Nat.cast_nonneg _)
    · exact le_rfl
  calc
    _ ≤ ∑ h ∈ Finset.Icc 1 (g-r), ENNReal.ofReal (A h) := by
      apply Finset.sum_le_sum
      intro h hh
      have he : h+(g+1-r-h)+r=g+1 := by
        have := (Finset.mem_Icc.mp hh).2
        omega
      exact unordered_marked_dipole_truncation_upper T RG MI hst hn₁ h11 h20 hr he θ _
        (by positivity)
    _ = ENNReal.ofReal (∑ h ∈ Finset.Icc 1 (g-r), A h) :=
      (ENNReal.ofReal_sum_of_nonneg (fun h _ => hA h)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have rows : (0=0 ∧ (∑ _ : Fin 1, r)=1 ∧ (1:ℕ)=1) ∨
          (0=1 ∧ (∑ _ : Fin 1, r)=1 ∧ (1:ℕ)=1) ∨
          (0=0 ∧ (∑ _ : Fin 1, r)=2 ∧ (1:ℕ)=1) ∨
          (0=0 ∧ (∑ _ : Fin 1, r)=2 ∧ (1:ℕ)=2) := by
        rcases (show r=1 ∨ r=2 by omega) with h₁ | h₂'
        · exact Or.inl ⟨rfl,by simpa only [Fin.sum_univ_one] using h₁,rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl,by simpa only [Fin.sum_univ_one] using h₂',rfl⟩))
      have hR := h g n hg₀ hn 0 1 (fun _ => r) (fun _ => hr) rows u hu θ hθ
      have htop : (if r=1 then g-1 else g-2)=g-r := by split_ifs <;> omega
      simp only [Fin.sum_univ_one,Nat.zero_add,htop] at hR
      refine le_trans (le_of_eq ?_) hR
      apply Finset.sum_congr rfl
      intro h hh
      rw [one_complement_genus_volume_eq g n h r hr (Finset.mem_Icc.mp hh).2 (by omega)]

end WP.V5.DenseGeometry
