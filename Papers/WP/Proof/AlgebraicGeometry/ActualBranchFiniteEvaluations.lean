import Papers.WP.Proof.AlgebraicGeometry.ActualBranchBoundedDegree

/-! Separate a finite set of field-valued points by a single ring element. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {B L I : Type} [CommRing B] [Field L] [CharZero L]

private theorem avoid (f : I → B →+ L) (h : ∀ i, ∃ x, f i x ≠ 0) (s : Finset I) :
    ∃ x, ∀ i ∈ s, f i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := h i
    let bad (j : I) : Set ℕ := {n | f j (x + n • y) = 0}
    have hb (j) (hj : j ∈ insert i s) : (bad j).Finite := by
      apply Set.Subsingleton.finite
      intro m hm n hn
      change f j (x + m • y) = 0 at hm
      change f j (x + n • y) = 0 at hn
      rw [map_add, map_nsmul, nsmul_eq_mul] at hm hn
      have hy' : f j y ≠ 0 := by
        intro h₀
        rcases Finset.mem_insert.mp hj with rfl | h'
        · exact hy h₀
        · rw [h₀, mul_zero, add_zero] at hm
          exact hx j h' hm
      exact Nat.cast_injective (R := L)
        (mul_right_cancel₀ hy' (add_left_cancel (hm.trans hn.symm)))
    obtain ⟨n, hn⟩ := ((Finset.finite_toSet (insert i s)).biUnion (t := bad) hb).exists_notMem
    exact ⟨x + n • y, fun j hj hj' => hn (Set.mem_biUnion hj hj')⟩

theorem separating_element [Finite I] (φ : I → B →+* L) (hφ : Function.Injective φ) :
    ∃ x, Function.Injective (fun i => φ i x) := by
  classical
  let J := {p : I × I // p.1 ≠ p.2}
  let f (j : J) := (φ j.val.1).toAddMonoidHom - (φ j.val.2).toAddMonoidHom
  have h (j : J) : ∃ x, f j x ≠ 0 := by
    by_contra! hx
    apply j.property
    apply hφ
    exact RingHom.ext fun x => sub_eq_zero.mp (hx x)
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨x, hx⟩ := avoid f h Finset.univ
  refine ⟨x, ?_⟩
  intro i j hij
  by_contra hne
  exact hx ⟨(i,j), hne⟩ (Finset.mem_univ _) (sub_eq_zero.mpr hij)


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
