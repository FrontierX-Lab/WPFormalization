import Papers.WP.Proof.Geometry.ActualCuspWordContinuity
import Papers.WP.Proof.Geometry.ActualCuspArcWordOrbit
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.Group

/-! Arc labels live in the original deck group modulo conjugacy by the
chosen peripheral subgroup. A full period is selected by a geometric
endpoint, independently of the representatives used in the sum. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Set Function
open scoped ENNReal

variable {G : Type*} [Group G]

variable (Q : G → ℝ) (p : G)
  (hQ : ∀ n a, Q (cuspConjugate p n a) = Q a)

include hQ in
theorem cuspSquare_conjugate (n : ℤ) (a : G) :
    cuspWordSquare Q p (cuspConjugate p n a) = cuspWordSquare Q p a := by
  have hm : cuspConjugate p n (a * p) = cuspConjugate p n a * p := by
    rw [cuspConjugate_mul, cuspConjugate_period]
  have hi : cuspConjugate p n (a * p⁻¹) = cuspConjugate p n a * p⁻¹ := by
    rw [cuspConjugate_mul, cuspConjugate_inv, cuspConjugate_period]
  rw [cuspWordSquare, ← hm, ← hi, hQ, hQ, hQ, cuspWordSquare]

include hQ in
theorem cuspTest_conjugate (n : ℤ) (a : G) :
    cuspArcTest Q p (cuspConjugate p n a) ↔ cuspArcTest Q p a := by
  have hm : cuspConjugate p n (a * p) = cuspConjugate p n a * p := by
    rw [cuspConjugate_mul, cuspConjugate_period]
  have hi : cuspConjugate p n (a * p⁻¹) = cuspConjugate p n a * p⁻¹ := by
    rw [cuspConjugate_mul, cuspConjugate_inv, cuspConjugate_period]
  have hc := cuspSquare_conjugate Q p hQ n
  have hs : cuspWordShift Q p (cuspConjugate p n a) = cuspWordShift Q p a := by
    rw [cuspWordShift, ← hm, ← hi, hQ, hQ, hc, cuspWordShift]
  have he (b : G) : cuspWordCrossing Q p (cuspConjugate p n a) (cuspConjugate p n b) =
      cuspWordCrossing Q p a b := by
    simp only [cuspWordCrossing, ← cuspConjugate_inv, ← cuspConjugate_mul, hc]
  rw [cuspArcTest, cuspArcTest, hc, hs]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · intro h b
    rw [← he b]
    exact h _
  · intro h b
    obtain ⟨b, rfl⟩ := cuspConjugate_surjective p n b
    rw [he]
    exact h _

def spectrumLength (r : ℝ) := 2 * Real.arcosh (Real.sqrt r / 2)

def spectrumGap (a : G) : ℝ≥0∞ := ENNReal.ofReal
  (1 + Real.exp ((spectrumLength (Q a) + spectrumLength (Q (a * p⁻¹))) / 2))⁻¹

open Classical in
def arcObservable (q : CuspOrbit p) : ℝ≥0∞ :=
  if cuspArcTest Q p q.out then spectrumGap Q p q.out else 0

open Classical in
include hQ in
theorem arcObservable_mk (a : G) :
    arcObservable Q p (cuspOrbit p a) =
      if cuspArcTest Q p a then spectrumGap Q p a else 0 := by
  have h : cuspOrbit p a = cuspOrbit p (cuspOrbit p a).out :=
    (Quotient.out_eq _).symm
  obtain ⟨n, hn⟩ := (cuspOrbit_eq_iff p _ _).mp h
  have hi : cuspConjugate p n (a * p⁻¹) = cuspConjugate p n a * p⁻¹ := by
    rw [cuspConjugate_mul, cuspConjugate_inv, cuspConjugate_period]
  simp only [arcObservable, ← hn, cuspTest_conjugate Q p hQ, spectrumGap, ← hi, hQ]

include hQ in
/-- Select the period using any *actual* horizontal coordinate on the
eligible words. Only equivariance on the nonzero summands is required. -/
theorem arcObservable_fundamental (u : G → ℝ) (d : Equiv.Perm ℤ) (hd : d 0 = 0)
    (hu : ∀ a, cuspArcTest Q p a → ∀ n : ℤ,
      u (cuspConjugate p n a) = u a + d n)
    (E : Set G) (hE : ∀ a, a ∈ E ↔ cuspArcTest Q p a ∧ u a ∈ Ico (0 : ℝ) 1) :
    (∑' q : CuspOrbit p, arcObservable Q p q) = ∑' a : E, spectrumGap Q p a.val := by
  classical
  let i (a : E) := cuspOrbit p a.val
  have hi : Injective i := by
    intro a b he
    obtain ⟨n, hn⟩ := (cuspOrbit_eq_iff p _ _).mp he
    obtain ⟨ha, ha'⟩ := (hE _).mp a.property
    have hb' := ((hE _).mp b.property).2
    rw [← hn, hu _ ha, ← Int.floor_eq_zero_iff, Int.floor_add_intCast] at hb'
    rw [← Int.floor_eq_zero_iff] at ha'
    have h₀ : n = 0 := d.injective (by omega)
    rw [h₀, cuspConjugate, zpow_zero, one_mul, inv_one, mul_one] at hn
    exact Subtype.ext hn
  have hs : support (arcObservable Q p) ⊆ range i := by
    intro q hq
    have ha : cuspArcTest Q p q.out := by
      by_contra hn
      exact hq (ite_eq_right hn)
    let n := d.symm (-⌊u q.out⌋)
    have hmem : cuspConjugate p n q.out ∈ E := by
      rw [hE, cuspTest_conjugate Q p hQ, hu _ ha, ← Int.floor_eq_zero_iff,
        Int.floor_add_intCast]
      exact ⟨ha, by simp only [n, Equiv.apply_symm_apply, add_neg_cancel]⟩
    refine ⟨⟨_, hmem⟩, Eq.trans ?_ (Quotient.out_eq q)⟩
    exact ((cuspOrbit_eq_iff p q.out _).mpr ⟨n, rfl⟩).symm
  rw [← hi.tsum_eq hs]
  exact tsum_congr fun a =>
    (arcObservable_mk Q p hQ a.val).trans (ite_eq_left ((hE _).mp a.property).1)

end WP.Geometry.HyperbolicGaps
