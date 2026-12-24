import Papers.WP.Proof.Analysis.Cohomology.Leibniz

/-! Degree-indexed exterior product on the actual real surface. Every degree is
retained. Products in degree above two have the uniquely possible value because
all such actual alternating tensors vanish, as proved in `Leibniz`. -/
noncomputable section
namespace WP.Geometry.ProjectiveWedge
open ProjectiveDeRham

def castForm {n m : ℕ} (h : n = m) (a : atlasForms n) : atlasForms m := h ▸ a

@[simp] theorem castForm_rfl {n : ℕ} (a : atlasForms n) : castForm rfl a = a := rfl

def wedge : (n m : ℕ) → atlasForms n → atlasForms m → atlasForms (n + m)
  | 0, m, a, b => castForm (Nat.zero_add m).symm (scalarProduct a b)
  | _n + 1, 0, a, b => scalarProduct b a
  | 1, 1, a, b => wedgeOne a b
  | _n + 2, _m + 1, _, _ => 0
  | 1, _m + 2, _, _ => 0

theorem wedge_one_one (a b : atlasForms 1) : wedge 1 1 a b = wedgeOne a b := rfl

theorem wedge_high_degree {n m : ℕ} (h : 2 < n + m) (a : atlasForms n) (b : atlasForms m) :
    wedge n m a b = 0 := atlasForm_high_degree_eq_zero h _

/-- The genuine graded Leibniz rule, for all degrees with the standard sign.
All transports merely identify associatively equal natural-number degrees. -/
theorem graded_leibniz (n m : ℕ) (a : atlasForms n) (b : atlasForms m) :
    atlasDifferential (n + m) (wedge n m a b) =
      castForm (by omega : (n + 1) + m = (n + m) + 1)
        (wedge (n + 1) m (atlasDifferential n a) b) +
      (-1 : ℝ) ^ n • castForm (by omega : n + (m + 1) = (n + m) + 1)
        (wedge n (m + 1) a (atlasDifferential m b)) := by
  by_cases hh : 2 < n + m + 1
  · exact (atlasForm_high_degree_eq_zero hh _).trans (atlasForm_high_degree_eq_zero hh _).symm
  · have h : n + m ≤ 1 := by omega
    have hn : n = 0 ∨ n = 1 := by omega
    rcases hn with rfl | rfl
    · have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl
      · change atlasDifferential 0 (scalarProduct a b) =
          scalarProduct b (atlasDifferential 0 a) + (1 : ℝ) • scalarProduct a (atlasDifferential 0 b)
        rw [one_smul]
        exact (global_scalar_zero_leibniz a b).trans (add_comm _ _)
      · change atlasDifferential 1 (scalarProduct a b) =
          wedgeOne (atlasDifferential 0 a) b + (1 : ℝ) • scalarProduct a (atlasDifferential 1 b)
        rw [one_smul]
        exact global_scalar_one_leibniz a b
    · have hm : m = 0 := by omega
      subst m
      have he := global_scalar_one_leibniz b a
      rw [wedgeOne_anticomm (atlasDifferential 0 b) a] at he
      simp only [pow_one]
      change atlasDifferential 1 (scalarProduct b a) =
        scalarProduct b (atlasDifferential 1 a) + (-1 : ℝ) • wedgeOne a (atlasDifferential 0 b)
      rw [neg_one_smul]
      exact he.trans (add_comm _ _)

end WP.Geometry.ProjectiveWedge
