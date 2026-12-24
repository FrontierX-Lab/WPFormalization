import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberChildren

/-! Reindex signed numerical children, with an explicit zero at a negative degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open Finset

open Leading MeasureTheory WP.V5.GenuineChildCut

open WP.PositiveConvolution

def natChildren (g p : ℕ) (d : List ℕ) : ℝ :=
  (∑ j ∈ Finset.range d.length, (2 * (d[j]! : ℝ) + 1) *
    (if p + d[j]! = 0 then 0 else coeff g ((p + d[j]! - 1) :: d.eraseIdx j).get)) +
  (if g = 0 then 0 else (1 / 2 : ℝ) * ∑ u ∈ Finset.range (p - 1),
    coeff (g - 1) (u :: (p - 2 - u) :: d).get) +
  (1 / 2 : ℝ) * ∑ u ∈ Finset.range (p - 1), ∑ k ∈ Finset.range (g + 1),
    ∑ I ∈ (Finset.range d.length).powerset,
      coeff k (u :: choose (fun i => decide (i ∈ I)) d).get *
      coeff (g - k) ((p - 2 - u) :: choose (fun i => !decide (i ∈ I)) d).get

theorem nat_merge (g p : ℕ) (d : List ℕ) (j : ℕ) (hj : j < d.length) :
    entry g (((p : ℤ) + (d.map Int.ofNat)[j]! - 1) :: (d.map Int.ofNat).eraseIdx j) =
      if p + d[j]! = 0 then 0 else coeff g ((p + d[j]! - 1) :: d.eraseIdx j).get := by
  have he : (d.map Int.ofNat)[j]! = ↑d[j]! := by
    simp only [List.length_map,hj,getElem!_pos,List.getElem_map,Int.ofNat_eq_natCast]
  rw [he,List.eraseIdx_map]
  split
  next hz =>
    apply ite_eq_right
    intro h
    have hh := h _ List.mem_cons_self
    omega
  next hp =>
    rw [← entry_nat,List.map_cons,
      show Int.ofNat (p + d[j]! - 1) = (p : ℤ) + d[j]! - 1 by
        rw [Int.ofNat_eq_natCast]; omega]

theorem unsigned (g p : ℕ) (d : List ℕ) :
    coeffChildren g p (d.map Int.ofNat) = natChildren g p d := by
  rw [coeffChildren,natChildren,List.length_map]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun j hj => ?_
    have ht := Finset.mem_range.mp hj
    have he : (d.map Int.ofNat)[j]! = ↑d[j]! := by
      simp only [List.length_map,ht,getElem!_pos,List.getElem_map,Int.ofNat_eq_natCast]
    rw [nat_merge g p d j ht,he,Int.cast_natCast]
  · split
    · rfl
    apply congrArg (fun x : ℝ => 1 / 2 * x)
    refine Finset.sum_congr rfl fun u hu => ?_
    have hv := Finset.mem_range.mp hu
    rw [← entry_nat,List.map_cons,List.map_cons,
      show Int.ofNat (p - 2 - u) = (p : ℤ) - 2 - u by rw [Int.ofNat_eq_natCast]; omega]
    rfl
  apply congrArg (fun x : ℝ => 1 / 2 * x)
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun I _ => ?_
  have hv := Finset.mem_range.mp hu
  rw [← entry_nat,← entry_nat,List.map_cons,List.map_cons,choose_selected,choose_complement,
    show Int.ofNat (p - 2 - u) = (p : ℤ) - 2 - u by rw [Int.ofNat_eq_natCast]; omega]
  rfl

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

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
