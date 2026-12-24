import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPants

/-! The positive-cuff recursion implies the geometric sorted descendant identity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}

theorem tested_separated (g a : ℕ) (d : List ℕ) :
    tested a d (separated g d.length) =
      ∑ u ∈ Finset.range (a - 1), ∑ h ∈ Finset.range (g + 1),
        ∑ I ∈ (Finset.range d.length).powerset,
          WP.weighted geometricPsi h ((u : ℤ) :: WP.selected (d.map Int.ofNat) I) *
          WP.weighted geometricPsi (g - h)
            (((a : ℤ) - 2 - u) :: WP.selected (d.map Int.ofNat) (Finset.range d.length \ I)) := by
  let F (h : ℕ) (I : Finset ℕ) := splitOff g h (fun j => decide (j ∈ I))
  let S := (Finset.range d.length).powerset
  unfold separated
  rw [tested_sum a d _ (fun h x L => ∑ I ∈ S, F h I x L)]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [tested_sum a d S (F h)]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  unfold F tested
  rw [extract_splitOff]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := Finset.mem_range.mp hu
  simp only [weight, List.map_cons, choose_selected, choose_complement,
    show Int.ofNat (a - 2 - u) = (a : ℤ) - 2 - u by rw [Int.ofNat_eq_natCast]; omega]
  rfl

theorem tested_rhs (g a : ℕ) (d : List ℕ) (hg : 2 ≤ g) (ha : 2 ≤ a) :
    tested a d (pants g d.length) = WP.dvvRHS geometricPsi g a (d.map Int.ofNat) := by
  rw [tested_pants, tested_joined _ _ _ ha, tested_handle, tested_separated,
    WP.dvvRHS, List.length_map, ite_eq_right (by omega : ¬ g = 0)]

def PositivePants : Prop :=
  ∀ (g : ℕ), 2 ≤ g → ∀ (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    0 < x → (∀ y ∈ L, 0 < y) → W g (x :: L) = pants g L.length x L

theorem PositivePants.weighted (h : PositivePants) (g a : ℕ) (d : List ℕ)
    (hg : 2 ≤ g) (ha : 2 ≤ a) (hd : d.length + 1 ≤ 3 * g - 3) :
    weight g (a :: d) = WP.dvvRHS geometricPsi g a (d.map Int.ofNat) := by
  rw [← tested_rhs _ _ _ hg ha, ← extract_front]
  refine extract_congr d fun L hl hp => pick_congr _ fun x hx => ?_
  exact (h g hg x L (by omega) hx hp).trans (by rw [hl])

theorem PositivePants.sorted (h : PositivePants) : SortedDVV := by
  intro g a d hg ha hp hd _
  have hp' := List.pairwise_cons.mp hp
  let e := d.map Int.toNat
  have he : e.map Int.ofNat = d := by
    unfold e
    rw [List.map_map]
    exact List.map_congr_left (fun i hi => Int.toNat_of_nonneg
      (le_trans (Int.natCast_nonneg _) (hp'.1 i hi))) |>.trans (List.map_id _)
  have H := h.weighted g a e hg ha (by simpa [e] using hd)
  rw [weight, List.map_cons, he] at H
  exact H

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
