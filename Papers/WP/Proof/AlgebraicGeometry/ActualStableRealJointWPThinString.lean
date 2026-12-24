import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinDefect
import Papers.WP.Proof.Intersection.GeneralMarkedString

/-! The string relation with all zero marks and background insertions retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

theorem defect_vanish (g : ℕ) (d : List ℤ)
    (h : ¬ Stable g d.length ∨ (∃ i ∈ d, i < 0) ∨
      d.sum ≠ 3 * (g : ℤ) - 3 + d.length) : defect P g d = 0 := by
  rw [defect,geometricPsi_vanish g d h,P.vanish g d h,sub_zero]

theorem defect_marked (g : ℕ) (d : List ℤ)
    (hs : Stable g d.length) {N : ℕ} (l : Fin N → ℕ) :
    defect P g (0::d ++ (backgroundDegrees l).map Int.ofNat) =
      (∑ j ∈ Finset.range d.length,
        defect P g (d.set j (d[j]!-1) ++ (backgroundDegrees l).map Int.ofNat)) +
      ∑ i : Fin N, (l i:ℝ)*defect P g (((i.val+1:ℕ):ℤ) :: d ++
        (backgroundDegrees (Function.update l i (l i-1))).map Int.ofNat) := by
  simp only [defect,KMZ.marked_lower g d hs l,psi_marked_background_string P g d hs l,
    mul_sub,Finset.sum_sub_distrib]
  ring

private theorem external (g : ℕ) (d L : List ℕ) {j : ℕ} (hj : j < d.length) :
    defect P g ((d.map Int.ofNat).set j ((d.map Int.ofNat)[j]! - 1) ++ L.map Int.ofNat) =
      if d[j]! = 0 then 0 else signed P g (d.set j (d[j]! - 1) ++ L) := by
  have hget : (d.map Int.ofNat)[j]! = (d[j]! : ℤ) := by simp [hj]
  rw [hget]
  split
  next h =>
    apply defect_vanish P
    exact Or.inr (Or.inl ⟨_, List.mem_append_left _
      (List.mem_set (by simpa only [List.length_map] using hj) _), by norm_num [h]⟩)
  next h =>
    unfold signed
    rw [List.map_append, List.map_set]
    have hc : ((d[j]! - 1 : ℕ) : ℤ) = (d[j]! : ℤ) - 1 := by omega
    simp only [Int.ofNat_eq_natCast, hc]

theorem mixed_string (g : ℕ) (d : List ℕ) (m : ℕ) (hs : WP.Stable g d.length) :
    mixedGap P g (0 :: d) m =
      (∑ j ∈ Finset.range d.length,
        if d[j]! = 0 then 0 else mixedGap P g (d.set j (d[j]! - 1)) m) +
      ∑ i : Fin m, insertionCoeff i.val * mixedGap P g ((i.val + 1) :: d) (m - (i.val + 1)) := by
  have ho (j : ℕ) :
      (if d[j]! = 0 then 0 else mixedGap P g (d.set j (d[j]! - 1)) m) =
        ∑ l ∈ backgrounds m, (if d[j]! = 0 then 0 else
          signed P g (d.set j (d[j]! - 1) ++ backgroundDegrees l)) * KMZ.mass l := by
    by_cases h : d[j]! = 0
    · simp [h]
    simp only [h, ite_false]
    rfl
  simp_rw [ho, ← lower_hit P g d m]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
  apply congrArg (· * KMZ.mass l)
  have h := defect_marked P g (d.map Int.ofNat) (by simpa using hs) l
  rw [List.length_map] at h
  unfold signed
  rw [List.cons_append, List.map_cons, List.map_append]
  refine h.trans (congrArg₂ (· + ·) ?_ ?_)
  · apply Finset.sum_congr rfl
    intro j hj
    exact external P g d _ (Finset.mem_range.mp hj)
  apply Finset.sum_congr rfl
  intro i _
  rw [List.map_append,List.map_cons,Int.ofNat_eq_natCast]

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
