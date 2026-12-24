import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutUnsigned

/-! All coefficient rows outside the dimension range vanish before integration. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting

open WP.PositiveConvolution

variable {g : ℕ} {P : WP.PsiTheory}

theorem entry_excess (g : ℕ) (d : List ℤ) (hd : signedDeficit g d < 0) : entry g d = 0 := by
  unfold entry
  split
  next he =>
    unfold coeff
    apply ite_eq_right
    rintro ⟨hs,h⟩
    rw [← List.sum_ofFn,List.ofFn_get] at h
    have hz := signedDeficit_map_nat g _ hs h
    rw [WP.map_ofNat_toNat d he] at hz
    omega
  rfl

theorem children_excess (g p : ℕ) (d : List ℤ) (hd : signedDeficit g ((p : ℤ) :: d) < 0) :
    coeffChildren g p d = 0 := by
  unfold coeffChildren
  have combine {a b : ℝ} (ha : a = 0) (hb : b = 0) : a + b = 0 := by rw [ha,hb,add_zero]
  refine combine (combine ?_ ?_) ?_
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [entry_excess _ _ (by rw [merged_deficit g p d j (Finset.mem_range.mp hj)]; exact hd),
      mul_zero]
  · split
    · rfl
    next hg =>
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ =>
        entry_excess _ _ (by rw [handle_deficit g p d u hg]; exact hd))
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ =>
    Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun I _ => ?_)
  have e := split_deficit g p d u k I (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [← e] at hd
  rcases lt_or_ge (signedDeficit k ((u : ℤ) :: WP.selected d I)) 0 with h|h
  · exact mul_eq_zero_of_left (entry_excess k _ h) _
  exact mul_eq_zero_of_right _ (entry_excess _ _ (by omega))

theorem raised_excess (g p l : ℕ) (d : List ℕ)
    (hd : WP.dimension g (d.length + 1) < (p :: d).sum + l) :
    coeffChildren g (p + l) (d.map Int.ofNat) = 0 := by
  apply children_excess
  simp only [signedDeficit,List.length_cons,List.length_map,List.sum_cons,WP.sum_map_int]
  rw [List.sum_cons] at hd
  unfold WP.dimension at hd
  omega

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
