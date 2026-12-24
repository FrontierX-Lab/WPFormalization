import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPieces

/-! Assembling the three operations from the length form of the cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}

def joined (g n : ℕ) (x : ℝ) (L : List ℝ) :=
  ∑ j ∈ Finset.range n, merge g j x L

def separated (g n : ℕ) (x : ℝ) (L : List ℝ) :=
  ∑ h ∈ Finset.range (g + 1), ∑ I ∈ (Finset.range n).powerset,
    splitOff g h (fun j => decide (j ∈ I)) x L

def pants (g n : ℕ) (x : ℝ) (L : List ℝ) :=
  joined g n x L + (1 / 2 : ℝ) * handle g x L + (1 / 2 : ℝ) * separated g n x L

def tested (a : ℕ) (d : List ℕ) (f : ℝ → List ℝ → ℝ) :=
  extract d (fun L => pick a (fun x => f x L))

theorem tested_sum {ι : Type} (a : ℕ) (d : List ℕ) (I : Finset ι)
    (f : ι → ℝ → List ℝ → ℝ) :
    tested a d (fun x L => ∑ i ∈ I, f i x L) = ∑ i ∈ I, tested a d (f i) := by
  have H (L : List ℝ) := pick_sum a I (fun i x => f i x L)
  rw [tested, funext H]
  exact extract_sum d I (fun i L => pick a fun x => f i x L)

theorem tested_pants (g a : ℕ) (d : List ℕ) :
    tested a d (pants g n) =
      tested a d (joined g n) + 1 / 2 * tested a d (handle g) +
      1 / 2 * tested a d (separated g n) := by
  have E (f h : List ℝ → ℝ) :
      extract d (fun L => f L + h L) = extract d f + extract d h :=
    (extract d).map_add f h
  simp only [tested, pants, pick_add, pick_const, E, extract_const]

theorem tested_joined (g a : ℕ) (d : List ℕ) (ha : 2 ≤ a) :
    tested a d (joined g d.length) = ∑ j ∈ Finset.range d.length,
      (2 * ((d.map Int.ofNat)[j]! : ℝ) + 1) * WP.weighted geometricPsi g
        (((a : ℤ) + (d.map Int.ofNat)[j]! - 1) :: (d.map Int.ofNat).eraseIdx j) := by
  unfold joined
  rw [tested_sum a d _ (fun j => merge g j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range.mp hj
  have he : (d.map Int.ofNat)[j]! = ↑d[j]! := by
    simp only [List.length_map, h, getElem!_pos, List.getElem_map, Int.ofNat_eq_natCast]
  rw [tested, extract_merge g a d j h (by omega), weight, List.map_cons, he,
    List.eraseIdx_map, Int.cast_natCast]
  rw [show Int.ofNat (a + d[j]! - 1) = (a : ℤ) + d[j]! - 1 by rw [Int.ofNat_eq_natCast]; omega]

theorem tested_handle (g a : ℕ) (d : List ℕ) :
    tested a d (handle g) = ∑ u ∈ Finset.range (a - 1),
      WP.weighted geometricPsi (g - 1) ((u : ℤ) :: ((a : ℤ) - 2 - u) :: d.map Int.ofNat) := by
  rw [tested, extract_handle]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := Finset.mem_range.mp hu
  rw [weight, List.map_cons, List.map_cons,
    show Int.ofNat (a - 2 - u) = (a : ℤ) - 2 - u by rw [Int.ofNat_eq_natCast]; omega]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
