import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCommonCohomology
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingOrderedSewing

/-! Only strictly positive boundary lengths with at least one label enter the descendant limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

def MassIdentity : Prop :=
  ∀ (g n : ℕ), 0 < n → WP.Stable g n → ∀ L : Fin n → ℝ, (∀ j, 0 < L j) →
    (actualWPModuliMeasure g n L Set.univ).toReal =
      ∑ d ∈ WP.degreeTuples g n, geometricBracket (cohomologyData g n) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)

namespace MassIdentity

theorem of_charts (h : PhysicalApproximation) : MassIdentity :=
  fun g n _ hs _ hL => (volume_on_joint_atlas hs _ cohomologyData_atlas _ _
    (h.total g n _ hs (fun j => (hL j).le))).2

theorem top (hs : WP.Stable g n) (d : Fin n → ℕ)
    (hd : ∑ i, d i = WP.dimension g n) :
    geometricBracket (cohomologyData g n) d =
      weight g (List.ofFn d) * 4 ^ (∑ i, d i) := by
  unfold geometricBracket weight WP.weighted WP.doubleWeight
  rw [ite_eq_left ⟨hs, hd.le⟩, Nat.sub_eq_zero_of_le hd.ge]
  dsimp only
  rw [mixed_identity hs _ cohomologyData_atlas, ← geometricPsi_ofFn hs]
  simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one,
    List.map_ofFn, List.prod_ofFn, Function.comp_apply,
    show ∀ k, (Int.ofNat k).toNat = k from fun _ => rfl]
  ring

def piece (g : ℕ) (d : Fin n → ℕ) (r : ℝ) :=
  geometricBracket (cohomologyData g n) d / 4 ^ (∑ i, d i) /
    r ^ (2 * (WP.dimension g n - ∑ i, d i))

theorem piece_le (g : ℕ) (d : Fin n → ℕ)
    (r : ℝ) (hr : 2 ≤ r) : |piece g d r| ≤ |piece g d 1| := by
  rw [piece, piece, one_pow, div_one, abs_div, abs_pow]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ (le_trans (by linarith) (le_abs_self r)))

theorem sheet_eq (h : MassIdentity) (g n : ℕ) (r : ℝ) (hr : 2 ≤ r)
    (L : List ℝ) (hl : L.length = n) (hn : 0 < n) (hL : ∀ x ∈ L, 0 ≤ x) :
    sheet g r L = ∑ d ∈ WP.degreeTuples g n, piece g d r * block (List.ofFn d) L := by
  subst n
  unfold sheet
  split
  next hs =>
    let x := L.get
    have he : List.ofFn x = L := List.ofFn_get L
    have hp : 0 < r := by linarith
    have hx (i : Fin L.length) : 0 ≤ r * x i := mul_nonneg hp.le (hL _ (L.get_mem i))
    by_cases hal : ∀ i, 0 < r * x i
    case neg =>
      push Not at hal
      obtain ⟨j,hj⟩ := hal
      have hj' : x j = 0 := (mul_eq_zero.mp (le_antisymm hj (hx j))).resolve_left hp.ne'
      have hz : (∏ i, L.get i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj'
      have hb (d : Fin L.length → ℕ) : block (List.ofFn d) L = 0 := by
        refine ((congrArg (block (List.ofFn d)) he.symm).trans (block_ofFn d x)).trans ?_
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [D,hj'])
      simp only [scaled,hz,hb,zero_mul,mul_zero,Finset.sum_const_zero]
    rw [scaled,h g _ hn hs _ hal, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hs := (WP.mem_degreeTuples_iff _ _ _).mp hd
    have ht : 2 * WP.dimension g L.length =
        (∑ i, 2 * d i) + 2 * (WP.dimension g L.length - ∑ i, d i) := by
      rw [← Finset.mul_sum]
      omega
    have hb : block (List.ofFn d) L = ∏ i, D (d i) (x i) :=
      (congrArg (block _) he.symm).trans (block_ofFn d x)
    rw [hb, ht, pow_add]
    simp only [D, mul_pow, pow_succ, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, piece]
    field_simp
    ring
  next hs =>
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    simp [piece, geometricBracket, WP.Stable, hs]

end MassIdentity

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
