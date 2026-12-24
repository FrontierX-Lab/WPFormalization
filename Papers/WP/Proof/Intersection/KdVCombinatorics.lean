import Papers.WP.Proof.Intersection.BackgroundSplitting
import Papers.WP.Proof.Intersection.TopDegree

/-!
# Labelled descendant convolution and string lowering

The separating terms of DVV and KdV sum over subsets of the labelled tail.
The operator that lowers each labelled degree in turn is a derivation for this
convolution. This supplies the finite combinatorial Leibniz rule needed when
applying the string equation to a separating sum.

All statements hold for arbitrary functions on lists of signed degrees.
No intersection-theoretic identity, KdV input, or geometric realization is used.
-/

noncomputable section
namespace WP

/-- Ordered splitting of a labelled descendant list between two factors. -/
def descendantConvolution (F G : List ℤ → ℝ) (L : List ℤ) : ℝ :=
  ∑ I ∈ (Finset.range L.length).powerset,
    F (selected L I) * G (selected L ((Finset.range L.length) \ I))

/-- Sum over lowering each labelled degree once. Negative degrees are retained. -/
def descendantLowering (F : List ℤ → ℝ) (L : List ℤ) : ℝ :=
  ∑ j ∈ Finset.range L.length, F (L.set j (L[j]! - 1))

@[simp] theorem descendantConvolution_nil (F G : List ℤ → ℝ) :
    descendantConvolution F G [] = F [] * G [] := by
  simp [descendantConvolution, selected]

@[simp] theorem descendantLowering_nil (F : List ℤ → ℝ) :
    descendantLowering F [] = 0 := by
  simp [descendantLowering]

/-- A distinguished label belongs to exactly one factor of the ordered split. -/
theorem descendantConvolution_cons (F G : List ℤ → ℝ) (a : ℤ) (L : List ℤ) :
    descendantConvolution F G (a :: L) =
      descendantConvolution (fun K => F (a :: K)) G L +
        descendantConvolution F (fun K => G (a :: K)) L := by
  have h := sum_selected_append [a] L (fun x y => F x * G y)
  simpa [descendantConvolution, selected,
    show ({0} : Finset ℕ).powerset = {∅, {0}} by decide,
    Finset.sum_insert, add_comm] using h

/-- The distinguished label is lowered once, or one of the remaining labels is lowered. -/
theorem descendantLowering_cons (F : List ℤ → ℝ) (a : ℤ) (L : List ℤ) :
    descendantLowering F (a :: L) =
      F ((a - 1) :: L) + descendantLowering (fun K => F (a :: K)) L := by
  simp [descendantLowering, Finset.sum_range_succ', add_comm]

theorem descendantConvolution_add_left (F H G : List ℤ → ℝ) (L : List ℤ) :
    descendantConvolution (fun K => F K + H K) G L =
      descendantConvolution F G L + descendantConvolution H G L := by
  simp [descendantConvolution, add_mul, Finset.sum_add_distrib]

theorem descendantConvolution_add_right (F G H : List ℤ → ℝ) (L : List ℤ) :
    descendantConvolution F (fun K => G K + H K) L =
      descendantConvolution F G L + descendantConvolution F H L := by
  simp [descendantConvolution, mul_add, Finset.sum_add_distrib]

theorem descendantLowering_add (F G : List ℤ → ℝ) (L : List ℤ) :
    descendantLowering (fun K => F K + G K) L =
      descendantLowering F L + descendantLowering G L := by
  simp [descendantLowering, Finset.sum_add_distrib]

/-- Labelled lowering satisfies the exact Leibniz rule for ordered splitting. -/
theorem descendantLowering_convolution (F G : List ℤ → ℝ) (L : List ℤ) :
    descendantLowering (descendantConvolution F G) L =
      descendantConvolution (descendantLowering F) G L +
        descendantConvolution F (descendantLowering G) L := by
  induction L generalizing F G with
  | nil => simp
  | cons a L ih =>
    simp only [descendantLowering_cons, descendantConvolution_cons]
    simp_rw [descendantLowering_add, ih, descendantConvolution_add_left,
      descendantConvolution_add_right]
    ring

/-- Ordered splitting is symmetric after exchanging its two factors. -/
theorem descendantConvolution_comm (F G : List ℤ → ℝ) (L : List ℤ) :
    descendantConvolution F G L = descendantConvolution G F L := by
  induction L generalizing F G with
  | nil => simp [mul_comm]
  | cons a L ih =>
    rw [descendantConvolution_cons, descendantConvolution_cons, ih,
      ih F (fun K => G (a :: K))]
    ring

/-- The two component marking counts add to the full marking count. -/
theorem descendantConvolution_length_weight (F G : List ℤ → ℝ) (a b : ℝ)
    (L : List ℤ) :
    descendantConvolution (fun K => (a + K.length) * F K) G L +
        descendantConvolution F (fun K => (b + K.length) * G K) L =
      (a + b + L.length) * descendantConvolution F G L := by
  unfold descendantConvolution
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hl : ((selected L I).length : ℝ) +
      (selected L ((Finset.range L.length) \ I)).length = L.length := by
    exact_mod_cast selected_partition_length L I
  rw [← hl]
  ring

theorem descendantLowering_append (F : List ℤ → ℝ) (A B : List ℤ) :
    descendantLowering F (A ++ B) =
      descendantLowering (fun K => F (K ++ B)) A +
        descendantLowering (fun K => F (A ++ K)) B := by
  induction A generalizing F with
  | nil => simp
  | cons a A ih =>
    simp only [List.cons_append, descendantLowering_cons, ih]
    ring

theorem descendantLowering_sum {ι : Type*} (s : Finset ι) (F : ι → List ℤ → ℝ)
    (L : List ℤ) :
    descendantLowering (fun K => ∑ i ∈ s, F i K) L =
      ∑ i ∈ s, descendantLowering (F i) L := by
  unfold descendantLowering
  exact Finset.sum_comm

theorem descendantConvolution_zero_left (G : List ℤ → ℝ) (L : List ℤ) :
    descendantConvolution (fun _ => 0) G L = 0 := by
  simp [descendantConvolution]

theorem descendantConvolution_zero_right (F : List ℤ → ℝ) (L : List ℤ) :
    descendantConvolution F (fun _ => 0) L = 0 := by
  simp [descendantConvolution]

/-- The empty labelled set is the convolution unit. -/
def emptyDescendant (L : List ℤ) : ℝ := if L = [] then 1 else 0

theorem descendantConvolution_empty_left (G : List ℤ → ℝ) (L : List ℤ) :
    descendantConvolution emptyDescendant G L = G L := by
  induction L generalizing G with
  | nil => simp [emptyDescendant]
  | cons a L ih =>
    rw [descendantConvolution_cons]
    have hz : (fun K => emptyDescendant (a :: K)) = fun _ => 0 := by
      funext K
      simp [emptyDescendant]
    rw [hz, descendantConvolution_zero_left, zero_add, ih]

theorem descendantConvolution_empty_right (F : List ℤ → ℝ) (L : List ℤ) :
    descendantConvolution F emptyDescendant L = F L := by
  rw [descendantConvolution_comm, descendantConvolution_empty_left]

/-- The labelled convolution of symmetric functions is symmetric. Multiplicities
are retained because the sum is over label subsets, rather than distinct values. -/
theorem descendantConvolution_perm (F G : List ℤ → ℝ)
    (hF : ∀ A B, A.Perm B → F A = F B)
    (hG : ∀ A B, A.Perm B → G A = G B)
    {A B : List ℤ} (hp : A.Perm B) :
    descendantConvolution F G A = descendantConvolution F G B := by
  induction hp generalizing F G with
  | nil => rfl
  | cons a hp ih =>
    rw [descendantConvolution_cons, descendantConvolution_cons]
    rw [ih (fun K => F (a :: K)) G
      (fun A B h => hF _ _ (h.cons a)) hG]
    rw [ih F (fun K => G (a :: K)) hF (fun A B h => hG _ _ (h.cons a))]
  | swap a b L =>
    simp only [descendantConvolution_cons]
    have hfab : (fun K => F (b :: a :: K)) = fun K => F (a :: b :: K) := by
      funext K
      exact hF _ _ (List.Perm.swap a b K)
    have hgab : (fun K => G (b :: a :: K)) = fun K => G (a :: b :: K) := by
      funext K
      exact hG _ _ (List.Perm.swap a b K)
    rw [hfab, hgab]
    ring
  | trans hp hq ihp ihq => exact (ihp F G hF hG).trans (ihq F G hF hG)

end WP
