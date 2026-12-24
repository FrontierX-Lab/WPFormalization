import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingCuts

/-! The first distinguished marking selects the positive side of each separating cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open ComplexEtale ComplexEtale.Pieces StableReal.Joint StableReal.Joint.Descendant

variable {g j : ℕ}

def value (g : ℕ) (L : List ℤ) (j : ℕ) (I : Finset ℕ) : ℝ :=
  if h : 0 < j ∧ j < g then pieceValue L I h else 0

theorem exchange (L : List ℤ) (I : Finset ℕ) (h : 0 < j ∧ j < g)
    (hI : I ⊆ Finset.range L.length) (hL : ∀ a ∈ L, 0 ≤ a) :
    value g L j I = value g L (g - j) (Finset.range L.length \ I) := by
  have hk : 0 < g - j ∧ g - j < g := by omega
  rw [value,value,dite_eq_left h,dite_eq_left hk,piece_value L I h hL,
    piece_value L _ hk hL,Finset.sdiff_sdiff_eq_self hI,Nat.sub_sub_self h.2.le,mul_comm]

def oriented (g : ℕ) (L : List ℤ) : ℝ :=
  ∑ j ∈ Finset.Ioo 0 g, ∑ I ∈ (Finset.range L.length).powerset with 0 ∈ I, value g L j I

theorem other_side (g : ℕ) (L : List ℤ) (h : 0 < L.length) (hL : ∀ a ∈ L, 0 ≤ a) :
    oriented g L =
      ∑ j ∈ Finset.Ioo 0 g, ∑ I ∈ (Finset.range L.length).powerset with 0 ∉ I, value g L j I := by
  have hj (k : ℕ) (hk : k ∈ Finset.Ioo 0 g) : g - k ∈ Finset.Ioo 0 g := by
    rw [Finset.mem_Ioo] at hk ⊢
    omega
  have hi (k : ℕ) (hk : k ∈ Finset.Ioo 0 g) : g - (g - k) = k :=
    Nat.sub_sub_self (Finset.mem_Ioo.mp hk).2.le
  refine Finset.sum_bij' (fun k _ => g - k) (fun k _ => g - k) hj hj hi hi ?_
  intro k hk
  let A := Finset.range L.length
  refine Finset.sum_bij' (fun I _ => A \ I) (fun I _ => A \ I) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,?_⟩
    exact fun ht => (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mp hI).2
  · intro I hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,?_⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr h,(Finset.mem_filter.mp hI).2⟩
  · intro I hI
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1)
  · intro I hI
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1)
  intro I hI
  exact exchange L I (Finset.mem_Ioo.mp hk)
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1) hL

theorem half (g : ℕ) (L : List ℤ) (h : 0 < L.length) (hL : ∀ a ∈ L, 0 ≤ a) :
    1 / 2 * ordered g L = oriented g L := by
  have he : ordered g L = oriented g L + oriented g L := by
    conv_rhs => rhs; rw [other_side g L h hL]
    rw [oriented,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (Finset.sum_filter_add_sum_filter_not _ (fun I => 0 ∈ I) (value g L k)).symm
  rw [he]
  ring

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
