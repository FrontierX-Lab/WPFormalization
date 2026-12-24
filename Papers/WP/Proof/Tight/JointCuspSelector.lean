import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Data.Set.Finite.Lemmas

/-! A measurable normalized selector for a countable orbit.
All shortest representatives share the mass equally. Short sublevel sets
are required to be finite, but no generic simplicity assumption is needed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspSelector

open Set Function MeasureTheory
open scoped ENNReal

variable {X Y C : Type*}
  (π : X → Y) (σ : Y → X) (m : C → X → X) (r : X → ℝ) (u : Y → ℝ≥0∞)

def best (y : Y) : ℝ≥0∞ :=
  ⨅ c, ENNReal.ofReal (r (m c (σ y)))

def wins (y : Y) (t : ℝ) : ℝ≥0∞ := by
  classical
  exact if ENNReal.ofReal t = best σ m r y then 1 else 0

def count (y : Y) : ℝ≥0∞ :=
  ∑' c, wins σ m r y (r (m c (σ y)))

def weight (x : X) : ℝ≥0∞ :=
  u (π x) * (count σ m r (π x))⁻¹ * wins σ m r (π x) (r x)

lemma wins_one {y : Y} {t : ℝ} (ht : ENNReal.ofReal t = best σ m r y) :
    wins σ m r y t = 1 := by simp [wins, ht]

lemma wins_zero {y : Y} {t : ℝ} (ht : ENNReal.ofReal t ≠ best σ m r y) :
    wins σ m r y t = 0 := by simp [wins, ht]

lemma invariant {x z : X} (he : π x = π z) (hr : r x = r z) :
    weight π σ m r u x = weight π σ m r u z := by
  rw [weight, he, hr, weight]

section Borel
variable [Countable C] [MeasurableSpace X] [MeasurableSpace Y]

lemma measurable_best (hs : Measurable σ) (hm : ∀ c, Measurable (m c)) (hr : Measurable r) :
    Measurable (best σ m r) :=
  Measurable.iInf fun c => (hr.comp ((hm c).comp hs)).ennreal_ofReal

lemma measurable_wins (hs : Measurable σ) (hm : ∀ c, Measurable (m c)) (hr : Measurable r)
    {Z : Type*} [MeasurableSpace Z] {f : Z → Y} {g : Z → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z => wins σ m r (f z) (g z)) := by
  unfold wins
  exact Measurable.ite
    (measurableSet_eq_fun hg.ennreal_ofReal ((measurable_best σ m r hs hm hr).comp hf))
    measurable_const measurable_const

lemma measurable_count (hs : Measurable σ) (hm : ∀ c, Measurable (m c)) (hr : Measurable r) :
    Measurable (count σ m r) :=
  Measurable.tsum fun c => measurable_wins σ m r hs hm hr measurable_id
    (hr.comp ((hm c).comp hs))

theorem measurable (hp : Measurable π) (hs : Measurable σ)
    (hm : ∀ c, Measurable (m c)) (hr : Measurable r) (hu : Measurable u) :
    Measurable (weight π σ m r u) :=
  ((hu.comp hp).mul ((measurable_count σ m r hs hm hr).comp hp).inv).mul
    (measurable_wins σ m r hs hm hr hp hr)

end Borel

section Normalization
variable [Nonempty C]

lemma attained (y : Y) (hf : ∀ A, Set.Finite {c | r (m c (σ y)) ≤ A}) :
    ∃ c, ENNReal.ofReal (r (m c (σ y))) = best σ m r y := by
  let c₀ := Classical.arbitrary C
  let f (c : C) := r (m c (σ y))
  obtain ⟨c, hc, h⟩ := Set.exists_min_image _ f (hf (f c₀)) ⟨c₀, show f c₀ ≤ f c₀ from le_rfl⟩
  refine ⟨c, le_antisymm (le_iInf fun a => ENNReal.ofReal_le_ofReal ?_) (iInf_le _ c)⟩
  by_cases ha : f a ≤ f c₀
  · exact h a ha
  exact (show f c ≤ f c₀ from hc).trans (le_of_not_ge ha)

lemma count_ne (y : Y) (hf : ∀ A, Set.Finite {c | r (m c (σ y)) ≤ A}) :
    count σ m r y ≠ 0 ∧ count σ m r y ≠ ⊤ := by
  classical
  obtain ⟨c, hc⟩ := attained σ m r y hf
  constructor
  · rw [count, ne_eq, ENNReal.tsum_eq_zero]
    intro h
    exact one_ne_zero ((wins_one σ m r hc).symm.trans (h c))
  · let A := max (r (m c (σ y))) 0
    rw [count, tsum_eq_sum (s := (hf A).toFinset)]
    · apply ne_of_lt
      apply ENNReal.sum_lt_top.mpr
      intro a _
      unfold wins
      split <;> simp
    intro a ha
    apply wins_zero
    intro he
    have hgt : A < r (m a (σ y)) := lt_of_not_ge fun h => ha ((hf A).mem_toFinset.mpr h)
    have hpos : 0 < r (m a (σ y)) := (le_max_right _ _).trans_lt hgt
    have hlt : ENNReal.ofReal (r (m c (σ y))) < ENNReal.ofReal (r (m a (σ y))) :=
      (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ((le_max_left _ _).trans_lt hgt)
    exact hlt.ne (hc.trans he.symm)

theorem normalized (x : X) (hπ : ∀ c, π (m c x) = π x)
    (hEq : ∀ F : ℝ → ℝ≥0∞,
      (∑' c, F (r (m c x))) = ∑' c, F (r (m c (σ (π x)))))
    (hf : ∀ A, Set.Finite {c | r (m c (σ (π x))) ≤ A}) :
    (∑' c, weight π σ m r u (m c x)) = u (π x) := by
  obtain ⟨h₀, ht⟩ := count_ne σ m r (π x) hf
  simp_rw [weight, hπ]
  rw [ENNReal.tsum_mul_left, hEq (wins σ m r (π x))]
  change u (π x) * (count σ m r (π x))⁻¹ * count σ m r (π x) = _
  rw [mul_assoc, ENNReal.inv_mul_cancel h₀ ht, mul_one]

end Normalization

end WP.V5.GenuineChildCut.CuspSelector
end
