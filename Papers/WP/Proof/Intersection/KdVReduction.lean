import Papers.WP.Proof.Intersection.KdVCombinatorics
import Papers.WP.Proof.Intersection.PrimitiveLower

/-!
# Exact finite reductions for the first KdV identity

These reductions use only the numerical ψ-theory laws. They do not import the
deferred KdV theorem. Inserting a degree-one descendant multiplies both sides by
the same dilaton factor, including every ordered separating term.

The unreduced first KdV identity remains open; these are checked reduction
lemmas, not a new assumed KdV interface or an existence claim.
-/

noncomputable section
namespace WP

/-- The family with a specified number of zero descendants. -/
def zeroDescendants (P : PsiTheory) (g k : ℕ) (L : List ℤ) : ℝ :=
  P.psi g (List.replicate k 0 ++ L)

theorem zeroDescendants_move_head (P : PsiTheory) (g k : ℕ) (a : ℤ) (L : List ℤ) :
    zeroDescendants P g k (a :: L) = P.psi g (a :: (List.replicate k 0 ++ L)) :=
  P.symmetry g _ _ List.perm_middle

theorem zeroDescendants_dilaton (P : PsiTheory) (g k : ℕ) (L : List ℤ)
    (hs : Stable g (k + L.length)) :
    zeroDescendants P g k (1 :: L) =
      (2 * (g : ℝ) - 2 + k + L.length) * zeroDescendants P g k L := by
  rw [zeroDescendants_move_head, P.dilaton g _ (by simpa using hs)]
  simp only [zeroDescendants, List.length_append, List.length_replicate, Nat.cast_add]
  ring

/-- With two zero descendants the only unstable dilaton child is the empty
genus-zero tail; its two sides both vanish by dimension. -/
theorem zeroDescendants_two_dilaton (P : PsiTheory) (g : ℕ) (L : List ℤ) :
    zeroDescendants P g 2 (1 :: L) =
      (2 * (g : ℝ) + L.length) * zeroDescendants P g 2 L := by
  by_cases hs : Stable g (2 + L.length)
  · rw [zeroDescendants_dilaton P g 2 L hs]
    ring
  · have hg : g = 0 := by unfold Stable at hs; omega
    have hL : L = [] := by
      apply List.length_eq_zero_iff.mp
      unfold Stable at hs
      omega
    subst g
    subst L
    have hz : P.psi 0 [0, 0, 1] = 0 := by
      apply P.vanish
      right
      right
      norm_num
    simp [zeroDescendants, hz]

/-- The two-zero separating sum appearing in the integrated first KdV equation. -/
def firstKdVSeparating (P : PsiTheory) (g : ℕ) (L : List ℤ) : ℝ :=
  ∑ j ∈ Finset.range (g + 1),
    descendantConvolution (zeroDescendants P j 2) (zeroDescendants P (g - j) 2) L

/-- Dilaton insertion multiplies the entire separating sum by its total Euler factor. -/
theorem firstKdVSeparating_dilaton (P : PsiTheory) (g : ℕ) (L : List ℤ) :
    firstKdVSeparating P g (1 :: L) =
      (2 * (g : ℝ) + L.length) * firstKdVSeparating P g L := by
  unfold firstKdVSeparating
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjg : j ≤ g := by have := Finset.mem_range.mp hj; omega
  rw [descendantConvolution_cons]
  simp_rw [zeroDescendants_two_dilaton]
  rw [descendantConvolution_length_weight]
  have hcast : ((g - j : ℕ) : ℝ) = (g : ℝ) - j := by rw [Nat.cast_sub hjg]
  rw [hcast]
  ring

/-- The exact proposition of the existing first integrated KdV theorem,
expressed using the explicit finite splitting sum. This definition supplies no proof. -/
def FirstKdVIdentity (P : PsiTheory) (g : ℕ) (L : List ℤ) : Prop :=
  (2 * (g : ℝ) + L.length - 1) * zeroDescendants P g 1 L =
    zeroDescendants P (g - 1) 4 L / 12 + firstKdVSeparating P g L / 2

/-- A checked identity for a tail implies the identity with a degree-one label inserted. -/
theorem firstKdVIdentity_dilaton (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) (L : List ℤ)
    (h : FirstKdVIdentity P g L) : FirstKdVIdentity P g (1 :: L) := by
  unfold FirstKdVIdentity at h ⊢
  rw [zeroDescendants_dilaton P g 1 L (by unfold Stable; omega),
    zeroDescendants_dilaton P (g - 1) 4 L (by unfold Stable; omega),
    firstKdVSeparating_dilaton]
  have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
    rw [Nat.cast_sub hg, Nat.cast_one]
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
  rw [hcast]
  nlinarith

theorem zeroDescendants_string (P : PsiTheory) (g k : ℕ) (L : List ℤ)
    (hs : Stable g (k + L.length)) :
    zeroDescendants P g k (0 :: L) = descendantLowering (zeroDescendants P g k) L := by
  rw [zeroDescendants_move_head, P.string g _ (by simpa using hs)]
  change descendantLowering (P.psi g) (List.replicate k 0 ++ L) = _
  rw [descendantLowering_append]
  have hz : descendantLowering (fun K => P.psi g (K ++ L)) (List.replicate k 0) = 0 := by
    unfold descendantLowering
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j < k := by simpa using hj
    have hget : (List.replicate k (0 : ℤ))[j]! = 0 := by simp [hj']
    rw [hget]
    apply P.vanish
    right
    left
    refine ⟨-1, ?_, by norm_num⟩
    apply List.mem_append_left
    simpa using List.mem_set (by simpa using hj') (-1 : ℤ)
  rw [hz, zero_add]
  rfl

/-- The missing stable string equation for the two-zero child is exactly the
three-point genus-zero initial value. -/
theorem zeroDescendants_two_string (P : PsiTheory) (g : ℕ) (L : List ℤ) :
    zeroDescendants P g 2 (0 :: L) = descendantLowering (zeroDescendants P g 2) L +
      if g = 0 then emptyDescendant L else 0 := by
  by_cases hs : Stable g (2 + L.length)
  · rw [zeroDescendants_string P g 2 L hs]
    have hz : (if g = 0 then emptyDescendant L else 0) = 0 := by
      split_ifs with hg
      · have hL : L ≠ [] := by intro h; subst L; subst g; norm_num [Stable] at hs
        simp [emptyDescendant, hL]
      · rfl
    rw [hz, add_zero]
  · have hg : g = 0 := by unfold Stable at hs; omega
    have hL : L = [] := by
      apply List.length_eq_zero_iff.mp
      unfold Stable at hs
      omega
    subst g
    subst L
    simp [zeroDescendants, emptyDescendant, P.base₀]

/-- String differentiation of the separating term, including its two unstable
three-point boundary contributions. -/
theorem firstKdVSeparating_string (P : PsiTheory) (g : ℕ) (L : List ℤ) :
    firstKdVSeparating P g (0 :: L) =
      descendantLowering (firstKdVSeparating P g) L + 2 * zeroDescendants P g 2 L := by
  have hterm (j : ℕ) :
      descendantConvolution (zeroDescendants P j 2) (zeroDescendants P (g - j) 2) (0 :: L) =
        descendantLowering
          (descendantConvolution (zeroDescendants P j 2) (zeroDescendants P (g - j) 2)) L +
          (if j = 0 then zeroDescendants P (g - j) 2 L else 0) +
          (if g - j = 0 then zeroDescendants P j 2 L else 0) := by
    rw [descendantConvolution_cons]
    simp_rw [zeroDescendants_two_string]
    rw [descendantConvolution_add_left, descendantConvolution_add_right,
      descendantLowering_convolution]
    by_cases hj : j = 0
    · subst j
      by_cases hg : g = 0 <;>
        simp only [Nat.sub_zero, hg, ite_true, ite_false,
          descendantConvolution_empty_left, descendantConvolution_empty_right,
          descendantConvolution_zero_right, add_zero] <;> ring
    · by_cases hgj : g - j = 0
      · simp only [hj, hgj, ite_true, ite_false,
          descendantConvolution_empty_right, descendantConvolution_zero_left, add_zero]
        ring
      · simp only [hj, hgj, ite_false, descendantConvolution_zero_left,
          descendantConvolution_zero_right, add_zero]
  unfold firstKdVSeparating
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, descendantLowering_sum]
  have hzero : (∑ j ∈ Finset.range (g + 1),
      if j = 0 then zeroDescendants P (g - j) 2 L else 0) = zeroDescendants P g 2 L := by
    simp
  have hgenus : (∑ j ∈ Finset.range (g + 1),
      if g - j = 0 then zeroDescendants P j 2 L else 0) = zeroDescendants P g 2 L := by
    rw [Finset.sum_eq_single g]
    · simp
    · intro j hj hjg
      have hjle : j ≤ g := by have := Finset.mem_range.mp hj; omega
      have hne : g - j ≠ 0 := by omega
      simp [hne]
    · simp
  rw [hzero, hgenus]
  ring

/-- String reduces a tail with a zero label to its finitely many labelled lowerings.
The separating boundary corrections account for the change in the Euler factor. -/
theorem firstKdVIdentity_string (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) (L : List ℤ)
    (h : ∀ j < L.length, FirstKdVIdentity P g (L.set j (L[j]! - 1))) :
    FirstKdVIdentity P g (0 :: L) := by
  have hsum : (2 * (g : ℝ) + L.length - 1) *
      descendantLowering (zeroDescendants P g 1) L =
        descendantLowering (zeroDescendants P (g - 1) 4) L / 12 +
          descendantLowering (firstKdVSeparating P g) L / 2 := by
    unfold descendantLowering
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simpa only [FirstKdVIdentity, List.length_set] using h j (Finset.mem_range.mp hj)
  have hz : zeroDescendants P g 2 L = descendantLowering (zeroDescendants P g 1) L := by
    have hs := zeroDescendants_string P g 1 L (by unfold Stable; omega)
    simpa [zeroDescendants] using hs
  unfold FirstKdVIdentity
  rw [zeroDescendants_string P g 1 L (by unfold Stable; omega),
    zeroDescendants_string P (g - 1) 4 L (by unfold Stable; omega),
    firstKdVSeparating_string, hz]
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
  linarith

theorem zeroDescendants_negative (P : PsiTheory) (g k : ℕ) (L : List ℤ)
    (hneg : ∃ a ∈ L, a < 0) : zeroDescendants P g k L = 0 := by
  apply P.vanish
  right
  left
  obtain ⟨a, ha, hlt⟩ := hneg
  exact ⟨a, List.mem_append_right _ ha, hlt⟩

theorem zeroDescendants_dimension (P : PsiTheory) (g k : ℕ) (L : List ℤ)
    (hd : L.sum ≠ 3 * (g : ℤ) - 3 + k + L.length) :
    zeroDescendants P g k L = 0 := by
  apply P.vanish
  right
  right
  simpa [add_assoc] using hd

/-- Negative descendants make both sides of the proposed KdV identity zero. -/
theorem firstKdVIdentity_negative (P : PsiTheory) (g : ℕ) (L : List ℤ)
    (hneg : ∃ a ∈ L, a < 0) : FirstKdVIdentity P g L := by
  have hz : firstKdVSeparating P g L = 0 := by
    unfold firstKdVSeparating descendantConvolution
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro I hI
    obtain ⟨a, ha, hlt⟩ := hneg
    have hmem := (selected_partition_perm L I).mem_iff.mpr ha
    rcases List.mem_append.mp hmem with hleft | hright
    · rw [zeroDescendants_negative P j 2 _ ⟨a, hleft, hlt⟩, zero_mul]
    · rw [zeroDescendants_negative P (g - j) 2 _ ⟨a, hright, hlt⟩, mul_zero]
  unfold FirstKdVIdentity
  rw [zeroDescendants_negative P g 1 L hneg,
    zeroDescendants_negative P (g - 1) 4 L hneg, hz]
  ring

/-- Outside its homogeneous degree, the proposed KdV identity is identically zero. -/
theorem firstKdVIdentity_wrong_dimension (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g)
    (L : List ℤ) (hd : L.sum ≠ 3 * (g : ℤ) - 2 + L.length) :
    FirstKdVIdentity P g L := by
  have hleft := zeroDescendants_dimension P g 1 L (by omega)
  have hright := zeroDescendants_dimension P (g - 1) 4 L (by omega)
  have hz : firstKdVSeparating P g L = 0 := by
    unfold firstKdVSeparating descendantConvolution
    apply Finset.sum_eq_zero
    intro j hj
    have hjg : j ≤ g := by have := Finset.mem_range.mp hj; omega
    apply Finset.sum_eq_zero
    intro I hI
    have hs := selected_partition_sum L I
    have hl : ((selected L I).length : ℤ) +
        (selected L ((Finset.range L.length) \ I)).length = L.length := by
      exact_mod_cast selected_partition_length L I
    by_cases hdim : (selected L I).sum = 3 * (j : ℤ) - 3 + 2 + (selected L I).length
    · rw [zeroDescendants_dimension P (g - j) 2 _ (by omega), mul_zero]
    · rw [zeroDescendants_dimension P j 2 _ hdim, zero_mul]
  unfold FirstKdVIdentity
  rw [hleft, hright, hz]
  ring

theorem zeroDescendants_perm (P : PsiTheory) (g k : ℕ) {A B : List ℤ}
    (hp : A.Perm B) : zeroDescendants P g k A = zeroDescendants P g k B :=
  P.symmetry g _ _ (hp.append_left _)

theorem firstKdVSeparating_perm (P : PsiTheory) (g : ℕ) {A B : List ℤ}
    (hp : A.Perm B) : firstKdVSeparating P g A = firstKdVSeparating P g B := by
  unfold firstKdVSeparating
  apply Finset.sum_congr rfl
  intro j hj
  exact descendantConvolution_perm _ _
    (fun A B h => zeroDescendants_perm P j 2 h)
    (fun A B h => zeroDescendants_perm P (g - j) 2 h) hp

theorem firstKdVIdentity_perm (P : PsiTheory) (g : ℕ) {A B : List ℤ}
    (hp : A.Perm B) : FirstKdVIdentity P g A ↔ FirstKdVIdentity P g B := by
  unfold FirstKdVIdentity
  rw [hp.length_eq, zeroDescendants_perm P g 1 hp,
    zeroDescendants_perm P (g - 1) 4 hp, firstKdVSeparating_perm P g hp]

/-- String, dilaton, and the zero conventions reduce first KdV to tails whose
degrees are all at least two. At fixed genus the core has at most `3g - 2` labels.
This is a reduction theorem: its core hypothesis is not asserted here. -/
theorem firstKdVIdentity_of_core (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g)
    (hcore : ∀ L : List ℤ, (∀ a ∈ L, 2 ≤ a) →
      L.sum = 3 * (g : ℤ) - 2 + L.length → L.length ≤ 3 * g - 2 →
        FirstKdVIdentity P g L) (L : List ℤ) : FirstKdVIdentity P g L := by
  suffices ∀ n : ℕ, ∀ L : List ℤ, L.length = n → FirstKdVIdentity P g L by
    exact this L.length L rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hlen
    by_cases hneg : ∃ a ∈ L, a < 0
    · exact firstKdVIdentity_negative P g L hneg
    by_cases hdim : L.sum = 3 * (g : ℤ) - 2 + L.length
    · by_cases hz : (0 : ℤ) ∈ L
      · let T := L.erase 0
        have hp : L.Perm (0 :: T) := List.perm_cons_erase hz
        have ht : T.length + 1 = n := by simpa [hlen] using hp.length_eq.symm
        apply (firstKdVIdentity_perm P g hp).mpr
        apply firstKdVIdentity_string P g hg T
        intro j hj
        exact ih T.length (by omega) _ (by simp)
      · by_cases ho : (1 : ℤ) ∈ L
        · let T := L.erase 1
          have hp : L.Perm (1 :: T) := List.perm_cons_erase ho
          have ht : T.length + 1 = n := by simpa [hlen] using hp.length_eq.symm
          apply (firstKdVIdentity_perm P g hp).mpr
          exact firstKdVIdentity_dilaton P g hg T (ih T.length (by omega) T rfl)
        · have htwo : ∀ a ∈ L, 2 ≤ a := by
            intro a ha
            have hnonneg : 0 ≤ a := by by_contra! h; exact hneg ⟨a, ha, h⟩
            have h0 : a ≠ 0 := fun h => hz (h ▸ ha)
            have h1 : a ≠ 1 := fun h => ho (h ▸ ha)
            omega
          have hsum := twice_length_le_sum L htwo
          exact hcore L htwo hdim (by omega)
    · exact firstKdVIdentity_wrong_dimension P g hg L hdim

end WP
