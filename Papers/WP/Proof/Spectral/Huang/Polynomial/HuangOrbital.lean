import Papers.WP.Proof.External.HyperbolicSurfacePacking
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Floor.Ring

/-! Literal orbital statistic in the existing same-G/H primitive catalog.
H uses unoriented primitives; the two orientations in Huang (3.1) cancel
the printed denominator factor 2. All positive repetitions are retained.
No orbital integration or spectral law is asserted for an arbitrary H. -/
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
universe u v w
namespace WP.V5.Spectral
open WP.External Real Finset MeasureTheory Set

def HuangTest (f : ℝ → ℝ) (T B : ℝ) : Prop :=
  0 ≤ T ∧ 0 ≤ B ∧ Measurable f ∧ Function.Even f ∧
    (∀ x, |f x| ≤ B) ∧ (∀ x, T < |x| → f x = 0)

def huangPrimitiveOrbital {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ γ ∈ H.shortPrimitive X T,
    ∑ ν ∈ Finset.Icc 1 ⌊T / H.length γ⌋₊,
      H.length γ * f ((ν : ℝ) * H.length γ) / sinh ((ν : ℝ) * H.length γ / 2)

def huangOrbitalExpectation {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (g n : ℕ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ X, huangPrimitiveOrbital H X f T ∂wpProbability G g n

def huangLeadingOrbital (f : ℝ → ℝ) : ℝ :=
  ∫ ℓ in Ioi 0, ∑' j : ℕ,
    2 * sinh (ℓ / 2) ^ 2 / sinh (((j + 1 : ℕ) : ℝ) * ℓ / 2) *
      f (((j + 1 : ℕ) : ℝ) * ℓ)

lemma huang_repetition_vanish (f : ℝ → ℝ) (T : ℝ)
    (hf : ∀ x, T < |x| → f x = 0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {ν : ℕ} (hν : ⌊T / ℓ⌋₊ < ν) : f ((ν : ℝ) * ℓ) = 0 := by
  have hh : T / ℓ < (ν : ℝ) := Nat.lt_of_floor_lt hν
  have hpos : 0 ≤ (ν : ℝ) * ℓ := by positivity
  exact hf _ (by rw [abs_of_nonneg hpos]; exact (div_lt_iff₀ hℓ).mp hh)

lemma huang_short_catalog_mono {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) {T U : ℝ} (hTU : T ≤ U) :
    H.shortPrimitive X T ⊆ H.shortPrimitive X U := by
  intro γ hγ
  exact (H.mem_shortPrimitive X U γ).mpr (((H.mem_shortPrimitive X T γ).mp hγ).trans hTU)

/-- The finite formula counts every supported primitive/repetition and does
not depend on an artificial cutoff. -/
theorem huangPrimitiveOrbital_cutoff_mono {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} (H : HyperbolicCurveGeometry.{u,v,w} G)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (f : ℝ → ℝ) {T U : ℝ}
    (hTU : T ≤ U) (hf : ∀ x, T < |x| → f x = 0) :
    huangPrimitiveOrbital H X f T = huangPrimitiveOrbital H X f U := by
  unfold huangPrimitiveOrbital
  calc
    _ = ∑ γ ∈ H.shortPrimitive X T,
        ∑ ν ∈ Finset.Icc 1 ⌊U / H.length γ⌋₊,
          H.length γ * f ((ν : ℝ) * H.length γ) / sinh ((ν : ℝ) * H.length γ / 2) := by
      apply sum_congr rfl
      intro γ _
      apply sum_subset
      · intro ν hν
        simp only [Finset.mem_Icc] at hν ⊢
        exact ⟨hν.1, hν.2.trans (Nat.floor_mono ((div_le_div_iff_of_pos_right (H.length_pos γ)).mpr hTU))⟩
      · intro ν hν hnν
        have hν' : ⌊T / H.length γ⌋₊ < ν := by
          simp only [Finset.mem_Icc] at hν hnν
          omega
        rw [huang_repetition_vanish f T hf (H.length_pos γ) hν']
        simp
    _ = _ := by
      apply sum_subset (huang_short_catalog_mono H X hTU)
      intro γ hγ hnγ
      apply sum_eq_zero
      intro ν hν
      have hlen : T < H.length γ := by
        have hh := H.mem_shortPrimitive X T γ
        exact lt_of_not_ge (fun h => hnγ (hh.mpr h))
      have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast (Finset.mem_Icc.mp hν).1
      have ht : T < (ν : ℝ) * H.length γ := hlen.trans_le
        (le_mul_of_one_le_left (H.length_pos γ).le hν1)
      rw [hf _ (by rwa [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg ν) (H.length_pos γ).le)])]
      simp

end WP.V5.Spectral
