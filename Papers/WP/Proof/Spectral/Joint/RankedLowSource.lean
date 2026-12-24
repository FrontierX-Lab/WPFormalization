import Papers.WP.Proof.External.SpectralGeometry
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Papers.WP.Proof.Spectral.Joint.RankedLowModes
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

/-! The actual positive subquarter sequence on the WP source, sorted with full
multiplicity and measured by the same low-energy point measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Task2.CriticalMoving.Wrappers

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral.ActualLowFamily

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)

/-- The stable source carries the full subquarter list. No rank is assigned on an
unstable type, for which the WP source supplies no chart. -/
def rankedSourceValue {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (j : ℕ) : Option ℝ :=
  if hs : WP.Stable g n then rankedValue (sourceLift W g n hs X).group (hG g n hs X) j
  else none

theorem rankedSourceValue_mem_iff {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (hj : 1 ≤ j)
    (f : ℝ → Prop) (hdown : ∀ x y, x ≤ y → f y → f x)
    (hf : MeasurableSet {e : ActualOperator.LowEnergy | f e.val}) :
    (∃ x, rankedSourceValue W hG X j = some x ∧ f x) ↔
      (j : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
        (hG g n hs X) {e | f e.val} := by
  rw [rankedSourceValue, dite_eq_left hs]
  exact rankedValue_mem_iff _ _ j hj f hdown hf

theorem rankedSourceValue_zero {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
    rankedSourceValue W hG X 0 = none := by
  unfold rankedSourceValue
  split <;> simp [rankedValue]

theorem rankedSourceValue_range {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (x : ℝ)
    (h : rankedSourceValue W hG X j = some x) : x ∈ Ioo (0 : ℝ) (1 / 4) := by
  unfold rankedSourceValue at h
  split at h
  · obtain ⟨i, _, rfl⟩ := (rankedValue_eq_iff _ _ _ _).mp h
    exact rankedEnergy_mem _ _ i
  · contradiction

theorem rankedSourceValue_preceding {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (i j : ℕ) (y : ℝ) (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : rankedSourceValue W hG X j = some y) :
    ∃ x, rankedSourceValue W hG X i = some x ∧ x ≤ y := by
  by_cases hs : WP.Stable g n
  · have h (k : ℕ) (hk : 1 ≤ k) := rankedSourceValue_mem_iff W hG hs X k hk
      (fun x => x ≤ y) (fun _ _ h h' => h.trans h')
      (measurableSet_le measurable_subtype_coe measurable_const)
    exact (h i hi).mpr ((Nat.cast_le.mpr hij).trans
      ((h j (hi.trans hij)).mp ⟨y, hj, le_rfl⟩))
  · simp [rankedSourceValue, hs] at hj

local instance : LocallyCompactSpace ActualOperator.LowEnergy :=
  isLocallyClosed_Ico.locallyCompactSpace

variable (Q : SpectralClassicalRegularity W hG)

include Q in
theorem rankedSourceValue_measurable (g n j : ℕ)
    (f : ℝ → Prop) (hdown : ∀ x y, x ≤ y → f y → f x)
    (hf : MeasurableSet {e : ActualOperator.LowEnergy | f e.val}) :
    MeasurableSet {X : G.Moduli g n (fun _ => 0) |
      ∃ x, rankedSourceValue W hG X j = some x ∧ f x} := by
  cases j with
  | zero => simp [rankedSourceValue_zero]
  | succ j =>
    by_cases hs : WP.Stable g n
    · simp_rw [rankedSourceValue_mem_iff W hG hs _ (j + 1) (by omega) f hdown hf]
      exact measurableSet_le measurable_const
        ((WP.Probability.pointMeasure_borel_eval_measurable hf).comp (Q.lowMeasurable g n hs))
    · simp [rankedSourceValue, hs]

/-- Assemble the spectral interface with the actual geometric pants inequalities
stated directly on the source counting measure. -/
def rankedSpectralGeometry
    (hmany : ∀ (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
      (j : ℕ) (ε : ℝ), 1 ≤ j → 0 < ε → ε < 1 / 4 → j + 1 ≤ H.pantsCount X (ε / 6) →
      (j : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
        (hG g n hs X) {e | e.val ≤ ε})
    (hsingle : ∃ c : ℝ, 0 < c ∧ ∀ (g n : ℕ) (hs : WP.Stable g n), 2 ≤ g →
      ∀ (X : G.Moduli g n (fun _ => 0)) (L : ℝ), 0 < L → L ≤ 1 → c * L < 1 / 4 →
      1 ≤ H.pantsCount X L → (1 : ℝ≥0∞) ≤
      ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
        (hG g n hs X) {e | e.val ≤ c * L}) :
    SpectralGeometry H where
  positiveEigenvalue := rankedSourceValue W hG
  index_zero := rankedSourceValue_zero W hG
  positive X j x h := (rankedSourceValue_range W hG X j x h).1
  initial_segment X i j y hi hij hj :=
    (rankedSourceValue_preceding W hG X i j y hi hij hj).imp (fun _ h => h.1)
  ordered X i j x y hi hij hx hy := by
    obtain ⟨z, hz, h⟩ := rankedSourceValue_preceding W hG X i j y hi hij hy
    exact (Option.some.inj (hz.symm.trans hx)) ▸ h
  measurable_le g n j a := rankedSourceValue_measurable W hG Q g n j
    (fun x => x ≤ a) (fun _ _ h h' => h.trans h')
    (measurableSet_le measurable_subtype_coe measurable_const)
  measurable_lt g n j a := rankedSourceValue_measurable W hG Q g n j
    (fun x => x < a) (fun _ _ h h' => h.trans_lt h')
    (measurableSet_lt measurable_subtype_coe measurable_const)
  many_pants g n hs X j ε hj hε hsmall hp :=
    (rankedSourceValue_mem_iff W hG hs X j hj (fun x => x ≤ ε) (fun _ _ h h' => h.trans h')
      (measurableSet_le measurable_subtype_coe measurable_const)).mpr
        (hmany g n hs X j ε hj hε hsmall hp)
  single_pant := by
    obtain ⟨c, hc, h⟩ := hsingle
    refine ⟨c, hc, ?_⟩
    intro g n hg X L hL h1 hsmall hp
    have hs : WP.Stable g n := by unfold WP.Stable; omega
    apply (rankedSourceValue_mem_iff W hG hs X 1 le_rfl (fun x => x ≤ c * L)
      (fun _ _ h h' => h.trans h') (measurableSet_le measurable_subtype_coe measurable_const)).mpr
    simpa only [Nat.cast_one] using h g n hs hg X L hL h1 hsmall hp

end WP.V5.Task2.CriticalMoving.Wrappers
