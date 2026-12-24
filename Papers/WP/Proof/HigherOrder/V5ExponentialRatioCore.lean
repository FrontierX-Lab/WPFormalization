import Papers.WP.Proof.HigherOrder.V5JointShiftMajorant
import Papers.WP.Proof.HigherOrder.ComplexRatioMajorant

/-! The actual loss-r ratio and child shift are jointly estimated, with their
literal finite cusp/genus factors and one common denominator budget. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma complex_shift_zero (f : PowerSeries ℂ) : ComplexCanonical.complexityShift 0 f = f := by
  simp [ComplexCanonical.complexityShift, ComplexCanonical.shiftVariable]

lemma actual_ratioCore_constant_one (F : ComplexCanonical.HierarchyJet) (p u s : ℕ)
    (hc : ∀ q, PowerSeries.constantCoeff (F.cusp q) = 1)
    (hg : ∀ q, PowerSeries.constantCoeff (F.genus q) = 1) :
    PowerSeries.constantCoeff (ComplexCanonical.ratioCoreSeries F p u s) = 1 := by
  simp [ComplexCanonical.ratioCoreSeries, ComplexCanonical.complexityShift_constant, hc, hg]

private lemma ratioFamily_majorant_product (r u : ℕ) (c g e : WP.HigherOrder.Series) :
    (∏ b ∈ Finset.range (r + u + 1), (if b < r then c else if b < r + u then g else e)) = c ^ r * g ^ u * e := by
  let Fs : ℕ → WP.HigherOrder.Series := fun b => if b < r then c else if b < r + u then g else e
  have hprodFs : (∏ b ∈ Finset.range (r + u + 1), Fs b) = c ^ r * g ^ u * e := by
    rw [Finset.prod_range_succ, Finset.prod_range_add]
    have hleft : (∏ b ∈ Finset.range r, Fs b) = c ^ r := by
      calc
        _ = ∏ _b ∈ Finset.range r, c := Finset.prod_congr rfl (fun b hb => by simp [Fs, Finset.mem_range.mp hb])
        _ = _ := by simp
    have hright : (∏ b ∈ Finset.range u, Fs (r + b)) = g ^ u := by
      calc
        _ = ∏ _b ∈ Finset.range u, g := Finset.prod_congr rfl (fun b hb => by
          simp [Fs, show ¬r + b < r by omega, show r + b < r + u by have := Finset.mem_range.mp hb; omega])
        _ = _ := by simp
    rw [hleft, hright]
    simp [Fs]
  exact hprodFs

private lemma ratioFamily_actual_product (F : ComplexCanonical.HierarchyJet) (p u s : ℕ) (f : PowerSeries ℂ) :
    let r := 2 * u + s
    let fs : ℕ → PowerSeries ℂ := fun b => if b < r then F.cusp (p - s + b) else if b < r + u then F.genus (p + 2 * (b - r)) else f
    let cs : ℕ → ℂ := fun b => if b < r then ((r - b : ℕ) : ℂ) else if b < r + u then 0 else r
    let ds : ℕ → ℕ := fun b => if b < r then 1 else 0
    (∏ b ∈ Finset.range (r + u + 1), ComplexCanonical.complexityShift (cs b) (fs b) *
      ((1 - C (cs b) * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ ds b) =
      ComplexCanonical.ratioCoreSeries F p u s * ComplexCanonical.complexityShift r f := by
  let r := 2 * u + s
  let fs : ℕ → PowerSeries ℂ := fun b =>
    if b < r then F.cusp (p - s + b) else if b < r + u then F.genus (p + 2 * (b - r)) else f
  let cs : ℕ → ℂ := fun b => if b < r then ((r - b : ℕ) : ℂ) else if b < r + u then 0 else r
  let ds : ℕ → ℕ := fun b => if b < r then 1 else 0
  have hprod : (∏ b ∈ Finset.range (r + u + 1), ComplexCanonical.complexityShift (cs b) (fs b) *
      ((1 - C (cs b) * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ ds b) =
      ComplexCanonical.ratioCoreSeries F p u s * ComplexCanonical.complexityShift r f := by
    rw [Finset.prod_range_succ, Finset.prod_range_add]
    have hleft : (∏ b ∈ Finset.range r, ComplexCanonical.complexityShift (cs b) (fs b) *
        ((1 - C (cs b) * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ ds b) =
        ∏ b ∈ Finset.range r, ComplexCanonical.complexityShift (r - b) (F.cusp (p - s + b)) *
          (1 - C ((r - b : ℕ) : ℂ) * PowerSeries.X)⁻¹ := by
      apply Finset.prod_congr rfl
      intro b hb
      have hbr := Finset.mem_range.mp hb
      simp only [fs, cs, ds, if_pos hbr, pow_one]
      rw [Nat.cast_sub hbr.le]
    have hright : (∏ b ∈ Finset.range u, ComplexCanonical.complexityShift (cs (r + b)) (fs (r + b)) *
        ((1 - C (cs (r + b)) * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ ds (r + b)) =
        ∏ b ∈ Finset.range u, F.genus (p + 2 * b) := by
      apply Finset.prod_congr rfl
      intro b hb
      have hbr : ¬r + b < r := by omega
      have hbu : r + b < r + u := by have := Finset.mem_range.mp hb; omega
      simp [fs, cs, ds, hbr, hbu, complex_shift_zero]
    rw [hleft, hright]
    simp only [fs, cs, ds, show ¬r + u < r by omega, lt_self_iff_false, ite_false, pow_zero, mul_one]
    rfl
  exact hprod

lemma actual_ratioCore_child_single_weight (F : ComplexCanonical.HierarchyJet) (p u s n j : ℕ)
    (S : ℝ) (hr : 1 ≤ 2 * u + s) (hn : n + (2 * u + s) ≤ j) (hS : (j : ℝ) ≤ S)
    (c g e : WP.HigherOrder.Series) (f : PowerSeries ℂ)
    (hc : ∀ k, 0 ≤ PowerSeries.coeff k c) (hg : ∀ k, 0 ≤ PowerSeries.coeff k g)
    (he : ∀ k, 0 ≤ PowerSeries.coeff k e)
    (hcusp : ∀ b ∈ Finset.range (2 * u + s), ∀ i : ℕ, i ≤ n →
      ‖PowerSeries.coeff i (F.cusp (p - s + b))‖ ≤ S ^ i * PowerSeries.coeff i c)
    (hgenus : ∀ b ∈ Finset.range u, ∀ i : ℕ, i ≤ n →
      ‖PowerSeries.coeff i (F.genus (p + 2 * b))‖ ≤ S ^ i * PowerSeries.coeff i g)
    (hf : ∀ i : ℕ, i ≤ n → ‖PowerSeries.coeff i f‖ ≤ S ^ i * PowerSeries.coeff i e) :
    ‖PowerSeries.coeff n (ComplexCanonical.ratioCoreSeries F p u s *
      ComplexCanonical.complexityShift ((2 * u + s : ℕ) : ℂ) f)‖ ≤
      Real.exp (2 * u + s : ℕ) * S ^ n *
        PowerSeries.coeff n (geometricMajorant * (c ^ (2 * u + s) * g ^ u * e)) := by
  let r := 2 * u + s
  let fs : ℕ → PowerSeries ℂ := fun b =>
    if b < r then F.cusp (p - s + b) else if b < r + u then F.genus (p + 2 * (b - r)) else f
  let Fs : ℕ → WP.HigherOrder.Series := fun b =>
    if b < r then c else if b < r + u then g else e
  let cs : ℕ → ℂ := fun b => if b < r then ((r - b : ℕ) : ℂ) else if b < r + u then 0 else r
  let ds : ℕ → ℕ := fun b => if b < r then 1 else 0
  have hds : (∑ b ∈ Finset.range (r + u + 1), ds b) = r := by
    rw [Finset.sum_range_succ, Finset.sum_range_add]
    have hleft : (∑ b ∈ Finset.range r, ds b) = r := by
      have hfun : ∀ b ∈ Finset.range r, ds b = 1 := by intro b hb; simp [ds, Finset.mem_range.mp hb]
      simp_rw [Finset.sum_congr rfl hfun]
      simp
    have hright : (∑ b ∈ Finset.range u, ds (r + b)) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      simp [ds, show ¬r + b < r by omega]
    rw [hleft, hright]
    simp [ds]
  have hcs (b : ℕ) (hb : b ∈ Finset.range (r + u + 1)) : ‖cs b‖ ≤ (r : ℝ) := by
    dsimp only [cs]
    split_ifs with hb1 hb2
    · rw [Complex.norm_natCast]
      exact_mod_cast Nat.sub_le r b
    · simp
    · rw [Complex.norm_natCast]
  have hFs (b : ℕ) (_hb : b ∈ Finset.range (r + u + 1)) (k : ℕ) : 0 ≤ PowerSeries.coeff k (Fs b) := by
    dsimp only [Fs]
    split_ifs
    · exact hc k
    · exact hg k
    · exact he k
  have hfs (b : ℕ) (hb : b ∈ Finset.range (r + u + 1)) (i : ℕ) (hi : i ≤ n) :
      ‖PowerSeries.coeff i (fs b)‖ ≤ S ^ i * PowerSeries.coeff i (Fs b) := by
    dsimp only [fs, Fs]
    split_ifs with hb1 hb2
    · exact hcusp b (Finset.mem_range.mpr hb1) i hi
    · exact hgenus (b - r) (Finset.mem_range.mpr (by omega)) i hi
    · exact hf i hi
  have hb := shifted_product_single_weight_bound (Finset.range (r + u + 1)) fs Fs cs ds
    (r : ℝ) S n j (Nat.cast_nonneg r) hS (by rw [hds]; exact hr) (by rw [hds]; omega)
    hcs hFs hfs
  have hprodFs : (∏ b ∈ Finset.range (r + u + 1), Fs b) = c ^ r * g ^ u * e :=
    ratioFamily_majorant_product r u c g e
  have hprod : (∏ b ∈ Finset.range (r + u + 1), ComplexCanonical.complexityShift (cs b) (fs b) *
      ((1 - C (cs b) * PowerSeries.X : PowerSeries ℂ)⁻¹) ^ ds b) =
      ComplexCanonical.ratioCoreSeries F p u s * ComplexCanonical.complexityShift r f :=
    ratioFamily_actual_product F p u s f
  conv at hb => lhs; rw [hprod]
  conv at hb => rhs; rw [hprodFs]
  exact hb

#print axioms actual_ratioCore_child_single_weight

end WP.HigherOrder.V5
