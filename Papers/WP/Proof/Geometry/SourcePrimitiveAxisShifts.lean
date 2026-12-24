import Papers.WP.Proof.Geometry.SourceQuotientMetricBalls
import Papers.WP.Proof.Geometry.HyperbolicCoincidentPrimitiveClasses
import Mathlib.Topology.Algebra.Order.Archimedean

/-! The true axis shifts in an actual quotient form a cyclic subgroup.
No choice of an SL lift of the original deck action is required. -/

noncomputable section
set_option autoImplicit false
universe u
open Set Metric
open scoped UpperHalfPlane

namespace WP.External.HyperbolicPacking.QuotientSurface

private def Shifts (S : QuotientSurface.{u}) (a : ℝ → ℍ) : AddSubgroup ℝ where
  carrier := {s | ∃ d : S.Γ, ∀ t, d.val (a t) = a (t + s)}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro p q ⟨d, hd⟩ ⟨e, he⟩
    refine ⟨d * e, fun t => ?_⟩
    change d.val (e.val (a t)) = _
    rw [he, hd]
    congr 1
    ring
  neg_mem' := by
    rintro p ⟨d, hd⟩
    refine ⟨d⁻¹, fun t => d.val.injective ?_⟩
    change d.val (d.val.symm (a t)) = d.val (a (t - p))
    rw [d.val.apply_symm_apply, hd, sub_add_cancel]

private theorem eq_of_deck_apply_eq (S : QuotientSurface.{u}) (d e : S.Γ)
    (x : ℍ) (h : d.val x = e.val x) : d = e := by
  have hh : (e⁻¹ * d : S.Γ).val x = x := by
    change e.val.symm (d.val x) = x
    rw [h, e.val.symm_apply_apply]
  exact inv_mul_eq_one.mp (S.free _ x hh) |>.symm

private theorem pow_apply_shift (S : QuotientSurface.{u}) (a : ℝ → ℍ)
    (d : S.Γ) (q : ℝ) (hd : ∀ t, d.val (a t) = a (t + q))
    (n : ℕ) (t : ℝ) : (d ^ n).val (a t) = a (t + n * q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change d.val ((d ^ n).val (a t)) = _
    rw [ih, hd, Nat.cast_succ]
    congr 1
    ring

private theorem zpow_apply_shift (S : QuotientSurface.{u}) (a : ℝ → ℍ)
    (d : S.Γ) (q : ℝ) (hd : ∀ t, d.val (a t) = a (t + q))
    (n : ℤ) (t : ℝ) : (d ^ n).val (a t) = a (t + n * q) := by
  cases n with
  | ofNat n => simpa using pow_apply_shift S a d q hd n t
  | negSucc n =>
    have hi (v : ℝ) : (d⁻¹ : S.Γ).val (a v) = a (v + -q) := by
      apply d.val.injective
      change d.val (d.val.symm (a v)) = d.val (a (v - q))
      rw [d.val.apply_symm_apply, hd, sub_add_cancel]
    rw [zpow_negSucc, ← inv_pow]
    simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_mul, mul_neg] using
      pow_apply_shift S a d⁻¹ (-q) hi (n+1) t

/-- Two primitive deck elements that act by nonzero translations on the
same genuine line are the same element up to inverse. -/
theorem eq_or_inv_of_axis_shifts (S : QuotientSurface.{u}) (a : ℝ → ℍ)
    (ha : Isometry a) (hD : range a ⊆ S.domain)
    (d e : S.Γ) (P Q : ℝ) (hP : 0 < P)
    (hd : ∀ t, d.val (a t) = a (t + P))
    (he : ∀ t, e.val (a t) = a (t + Q))
    (hpd : primitiveElement S.Γ d) (hpe : primitiveElement S.Γ e) :
    e = d ∨ e = d⁻¹ := by
  let D := Shifts S a
  have hPd : P ∈ D := ⟨d, hd⟩
  have hQd : Q ∈ D := ⟨e, he⟩
  obtain ⟨r, hr, hlocal⟩ := S.exists_project_isometry_on_domain_ball (a 0)
  have hgap : Disjoint (D : Set ℝ) (Ioo 0 r) := by
    refine Set.disjoint_left.mpr ?_
    rintro s ⟨δ, hδ⟩ hs
    have hA0 : a 0 ∈ ball (a 0) r ∩ S.domain := ⟨mem_ball_self hr, hD (mem_range_self 0)⟩
    have hAs : a s ∈ ball (a 0) r ∩ S.domain := by
      refine ⟨?_, hD (mem_range_self s)⟩
      rw [mem_ball, ha.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2
    have hj : S.project (a 0) = S.project (a s) :=
      (S.fibers _ hA0.2 _ hAs.2).mpr ⟨δ, by simpa only [zero_add] using hδ 0⟩
    have hh := hlocal _ hA0 _ hAs
    rw [hj, dist_self, ha.dist_eq] at hh
    exact hs.1.ne' (dist_eq_zero.mp hh.symm).symm
  have hbot : D ≠ ⊥ := fun h => hP.ne' (by simpa [h] using hPd)
  obtain ⟨q, hq⟩ := AddSubgroup.exists_isLeast_pos hbot hr hgap
  have hgen : D = AddSubgroup.zmultiples q := by
    rw [AddSubgroup.zmultiples_eq_closure]
    exact AddSubgroup.cyclic_of_min hq
  obtain ⟨b, hb⟩ := hq.1.1
  have existsPow (δ : S.Γ) (s : ℝ) (hδ : ∀ t, δ.val (a t) = a (t+s)) :
      ∃ n : ℤ, (n : ℝ) * q = s ∧ δ = b ^ n := by
    have hs : s ∈ D := ⟨δ, hδ⟩
    rw [hgen, AddSubgroup.mem_zmultiples_iff] at hs
    obtain ⟨n, hn⟩ := hs
    have hrn : (n : ℝ) * q = s := by simpa only [zsmul_eq_mul] using hn
    refine ⟨n, hrn, S.eq_of_deck_apply_eq δ (b ^ n) (a 0) ?_⟩
    rw [hδ, zpow_apply_shift S a b q hb n, hrn]
  obtain ⟨m, hm, hmd⟩ := existsPow d P hd
  obtain ⟨n, _, hne⟩ := existsPow e Q he
  have hmb : 0 < m := by
    have hmreal : (0 : ℝ) < m := (mul_pos_iff_of_pos_right hq.1.2).mp (hm ▸ hP)
    exact_mod_cast hmreal
  lift m to ℕ using hmb.le
  have hm1 : m = 1 := by
    by_contra hh
    have hm0 : 0 < m := by exact_mod_cast hmb
    apply hpd b m (by omega)
    simpa using hmd.symm
  have hdb : d = b := by simpa [hm1] using hmd
  rw [hdb]
  exact WP.Geometry.HyperbolicModel.FreeLoops.eq_or_inv_of_primitive_zpow b e hpe n hne

end WP.External.HyperbolicPacking.QuotientSurface
