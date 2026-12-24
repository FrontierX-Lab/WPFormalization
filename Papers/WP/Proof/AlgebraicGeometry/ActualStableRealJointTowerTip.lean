import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerShape

/-! Contributions of the two backgrounds containing a single long insertion. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower

open Universal Polynomial

variable {m : ℕ} (P : PsiTheory) (g : ℕ)

private theorem prod_tip (hm : 6 ≤ m) (i : Fin m) (hi : 3 ≤ i.val) (a b : ℕ) :
    (∏ j, atomPoly j.val (tip i a b j)) = atomPoly 0 a * atomPoly 1 b * kernel i.val := by
  let l := shape (m := m) a b 0
  have hz (n : ℕ) : atomPoly n 0 = 1 := by simp [atomPoly]
  have hl : l i = 0 := by simp [l,shape,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega]
  have h : (∏ j, atomPoly j.val (l j)) = atomPoly 0 a * atomPoly 1 b := by
    rw [shape_prod hm _ _ _ _ hz,hz,mul_one]
  rw [← h,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => atomPoly j.val (l j)) (Finset.mem_univ i)]
  have he : tip i a b i = 1 := by
    change Function.update l i (l i + 1) i = 1
    rw [Function.update_self,hl]
  rw [hl,hz,mul_one,he,show atomPoly i.val 1 = kernel i.val by simp [atomPoly]]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [tip,Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem tip_term (hm : 6 ≤ m) (i : Fin m) (hi : 3 ≤ i.val) (a b : ℕ) :
    term P g (tip i a b) =
      C (C (signed P g ((i.val + 2) :: (List.replicate a 2 ++ List.replicate b 3)))) *
      (atomPoly 0 a * atomPoly 1 b * kernel i.val) := by
  have hp := tip_perm hm i a b
  have hv : signed P g (backgroundDegrees (tip i a b)) =
      signed P g ((i.val + 2) :: (List.replicate a 2 ++ List.replicate b 3)) :=
    defect_perm P g _ _ (hp.symm.map _)
  rw [term,hv,prod_tip hm i hi]

theorem short_term (hm : 6 ≤ m)
    (u : Fin m) (hu : u.val = m - 3) {l : Fin m → ℕ} (hl : l ∈ backgrounds m)
    (ha : l ≠ tip u 2 0) (hb : l ≠ tip u 0 1) (h : grade l ≤ 5) : term P g l = 0 := by
  obtain ⟨i,a,b,rfl,h₁,h₂⟩ := short hm hl h
  have hne : a + 2*b ≠ 2 := by
    intro he
    have heu : i = u := Fin.ext (by omega)
    subst i
    rcases (show (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ha rfl
    exact hb rfl
  have hz : b = 0 := by omega
  subst b
  rw [tip_term P g hm i (by omega)]
  have he : signed P g ((i.val + 2) :: (List.replicate a 2 ++ List.replicate 0 3)) = 0 := by
    have hx : a ≤ 1 := by omega
    apply sub_eq_zero.mpr
    apply narrow_agree
    simp only [List.replicate_zero,List.append_nil,List.map_cons,List.map_replicate]
    exact narrow_twos _ a (.inr hx)
  rw [he,map_zero,map_zero,zero_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower
