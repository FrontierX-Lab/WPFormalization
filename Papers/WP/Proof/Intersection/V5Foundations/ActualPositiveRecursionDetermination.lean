import Papers.WP.Proof.Intersection.V5Foundations.ActualPositiveRecursionUniqueness
/-! The actual numerical amplitudes satisfy every ordinary comparison-array
rule; uniqueness therefore identifies the candidate, with no new assumption. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsRecursionProof
open Set
open WP.V5.Task2.Foundations

lemma normInt_natural (P : PsiTheory) (g : ℕ) (d : List ℕ) (Y : ℝ) :
    normInt P g (d.map Int.ofNat) Y = normalized P g d Y := by
  change (if ∀ k ∈ d.map Int.ofNat, 0 ≤ k then
    normalized P g ((d.map Int.ofNat).map Int.toNat) Y else 0) = normalized P g d Y
  have hpos : ∀ k ∈ d.map Int.ofNat, 0 ≤ k := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
    exact Int.natCast_nonneg _
  rw [ite_eq_left hpos]
  simp only [List.map_map,Function.comp_def,Int.ofNat_eq_natCast,Int.toNat_natCast,List.map_id']

lemma actual_normInt_vanishes (P : PsiTheory) (Y : ℝ) (g : ℕ) (ds : List ℤ)
    (h : ¬ Stable g ds.length ∨ (∃ k ∈ ds, k < 0) ∨
      3*(g:ℤ)-3+ds.length < ds.sum) : normInt P g ds Y = 0 := by
  rcases h with hs|hneg|hex
  · change (if ∀ k ∈ ds, 0 ≤ k then normalized P g (ds.map Int.toNat) Y else 0)=0
    split_ifs
    · exact normalized_unstable P g _ Y (by simpa only [List.length_map] using hs)
    · rfl
  · have hp : ¬∀ k ∈ ds, 0 ≤ k := by
      obtain ⟨k,hk,hlt⟩ := hneg
      intro hall
      have := hall k hk
      omega
    change (if ∀ k ∈ ds, 0 ≤ k then normalized P g (ds.map Int.toNat) Y else 0)=0
    exact ite_eq_right hp
  · exact signed_normalized_excess P g ds Y hex

theorem positive_recursion_unique_proved (P : PsiTheory) (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (U : ℕ → List ℤ → ℝ)
    (hzero : ∀ g ds, (¬ Stable g ds.length ∨ (∃ k ∈ ds, k < 0) ∨
      3*(g:ℤ)-3+ds.length < ds.sum) → U g ds = 0)
    (_hperm : ∀ g ds es, ds.Perm es → U g ds = U g es)
    (hbase₀ : U 0 [0,0,0] = 1) (hbase₁ : U 1 [1] = 1/8)
    (hbase₂ : U 1 [0] = theta Y 1/8)
    (hrec : ∀ g pivot d, 2 ≤ complexity g (d.length+1) →
      (pivot::d).sum ≤ dimension g (d.length+1) →
      U g ((pivot:ℤ)::d.map Int.ofNat) = candidatePositiveRHS U g pivot d Y) :
    ∀ g ds, 1 ≤ ds.length → U g ds = normInt P g ds Y := by
  let V : ℕ → List ℤ → ℝ := fun g ds => normInt P g ds Y
  have hV₀ : V 0 [0,0,0] = 1 := by
    change normInt P 0 (([0,0,0]:List ℕ).map Int.ofNat) Y=1
    rw [normInt_natural]
    exact (initial_amplitudes P Y hY).1
  have hV₁ : V 1 [1] = 1/8 := by
    change normInt P 1 (([1]:List ℕ).map Int.ofNat) Y=1/8
    rw [normInt_natural]
    exact (initial_amplitudes P Y hY).2.1
  have hV₂ : V 1 [0] = theta Y 1/8 := by
    change normInt P 1 (([0]:List ℕ).map Int.ofNat) Y=theta Y 1/8
    rw [normInt_natural]
    exact (initial_amplitudes P Y hY).2.2
  have hrecV : ∀ g pivot d, 2 ≤ complexity g (d.length+1) →
      (pivot::d).sum ≤ dimension g (d.length+1) →
      V g ((pivot:ℤ)::d.map Int.ofNat) = candidatePositiveRHS V g pivot d Y := by
    intro g pivot d hh hd
    change normInt P g ((pivot::d).map Int.ofNat) Y = candidatePositiveRHS V g pivot d Y
    rw [normInt_natural]
    change normalized P g (pivot::d) Y = positiveRHS P g pivot d Y
    exact positive_recursion P g pivot d Y hh hd hY
  exact signed_arrays_unique Y U V hzero (actual_normInt_vanishes P Y)
    (hbase₀.trans hV₀.symm) (hbase₁.trans hV₁.symm) (hbase₂.trans hV₂.symm) hrec hrecV

end WP.V5.FoundationsRecursionProof
