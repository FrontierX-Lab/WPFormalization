import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZMarkedLower

/-! The string equation on the actual geometric background sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace KMZ

private theorem external (g : ℕ) (d L : List ℕ) {j : ℕ} (hj : j < d.length) :
    geometricPsi g ((d.map Int.ofNat).set j ((d.map Int.ofNat)[j]! - 1) ++ L.map Int.ofNat) =
      if d[j]! = 0 then 0 else pureValue g (d.set j (d[j]! - 1) ++ L) := by
  have hget : (d.map Int.ofNat)[j]! = (d[j]! : ℤ) := by simp [hj]
  rw [hget]
  split
  next h =>
    apply geometricPsi_vanish
    exact Or.inr (Or.inl ⟨_, List.mem_append_left _
      (List.mem_set (by simpa only [List.length_map] using hj) _), by norm_num [h]⟩)
  next h =>
    unfold pureValue
    rw [List.map_append, List.map_set]
    have hc : ((d[j]! - 1 : ℕ) : ℤ) = (d[j]! : ℤ) - 1 := by omega
    simp only [Int.ofNat_eq_natCast, hc]

theorem backgroundSum_string (g : ℕ) (d : List ℕ) (m : ℕ) (hs : WP.Stable g d.length) :
    backgroundSum g (0 :: d) m =
      (∑ j ∈ Finset.range d.length,
        if d[j]! = 0 then 0 else backgroundSum g (d.set j (d[j]! - 1)) m) +
      ∑ i : Fin m, insertionCoeff i.val * backgroundSum g ((i.val + 1) :: d) (m - (i.val + 1)) := by
  have ho (j : ℕ) :
      (if d[j]! = 0 then 0 else backgroundSum g (d.set j (d[j]! - 1)) m) =
        ∑ l ∈ backgrounds m, (if d[j]! = 0 then 0 else
          pureValue g (d.set j (d[j]! - 1) ++ backgroundDegrees l)) * mass l := by
    by_cases h : d[j]! = 0
    · simp [h]
    simp only [h, ite_false]
    rfl
  simp_rw [ho, ← lower_insertion g d m]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
  apply congrArg (· * mass l)
  have h := marked_lower g (d.map Int.ofNat) (by simpa using hs) l
  rw [List.length_map] at h
  unfold pureValue
  rw [List.cons_append, List.map_cons, List.map_append]
  refine h.trans (congrArg₂ (· + ·) ?_ ?_)
  · apply Finset.sum_congr rfl
    intro j hj
    exact external g d _ (Finset.mem_range.mp hj)
  apply Finset.sum_congr rfl
  intro i _
  rw [List.map_append,List.map_cons,Int.ofNat_eq_natCast]

end KMZ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
