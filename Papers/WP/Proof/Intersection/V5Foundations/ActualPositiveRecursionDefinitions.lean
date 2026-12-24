import Papers.WP.Proof.Statements.Comparison
/-! The original finite candidate positive recursion, byte-extracted. -/
noncomputable section
namespace WP.V5.Task2.Foundations
/-- The positive recursion on a candidate array, with exactly the original
finite merger, handle and ordered separating sums. Used only to state uniqueness;
it does not replace the actual normalized amplitudes. -/
def candidatePositiveRHS (U : ℕ → List ℤ → ℝ) (g pivot : ℕ) (d : List ℕ) (Y : ℝ) : ℝ :=
  let m := deficit g (pivot::d)
  (∑ j ∈ Finset.range d.length, (2*(d[j]!:ℝ)+1)*
    ∑ l ∈ Finset.range (m+1), theta Y l * U g
      (((pivot:ℤ)+d[j]!+l-1)::((d.eraseIdx j).map Int.ofNat))) +
  (if g=0 then 0 else (1/2:ℝ)*∑ l ∈ Finset.range (m+1), theta Y l *
    ∑ u ∈ Finset.range (pivot+l-1), U (g-1)
      ((u:ℤ)::((pivot:ℤ)+l-2-u)::d.map Int.ofNat)) +
  (1/2:ℝ)*∑ l ∈ Finset.range (m+1), theta Y l *
    ∑ u ∈ Finset.range (pivot+l-1), ∑ g₁ ∈ Finset.range (g+1),
      ∑ I ∈ (Finset.range d.length).powerset,
        U g₁ ((u:ℤ)::selected (d.map Int.ofNat) I) *
        U (g-g₁) (((pivot:ℤ)+l-2-u)::selected (d.map Int.ofNat) ((Finset.range d.length) \ I))


end WP.V5.Task2.Foundations
