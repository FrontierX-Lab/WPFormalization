import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutRecursion

/-! Unsigned rows of the convolution with the invalid merge kept at zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting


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

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
