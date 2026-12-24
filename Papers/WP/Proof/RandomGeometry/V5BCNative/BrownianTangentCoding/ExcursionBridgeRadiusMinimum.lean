import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Monotonicity of the minimum radius under a displacement of one
coordinate on an interval where that coordinate has a fixed sign. -/

noncomputable section

set_option autoImplicit false

open Set WithLp MeasureTheory TopologicalSpace

namespace WP.V5.Brownian.TangentCoding

variable {J : Type} [TopologicalSpace J]

/-- The radius after a constant change of one coordinate. -/
def shiftedBridgeRadius (f : Fin 3 → C(J, ℝ)) (i : Fin 3) (s : ℝ) (x : J) : ℝ :=
  ‖(toLp 2 (fun j : Fin 3 => f j x + if j = i then s else 0) : EuclideanSpace ℝ (Fin 3))‖

theorem continuous_shiftedBridgeRadius (f : Fin 3 → C(J, ℝ)) (i : Fin 3) (s : ℝ) :
    Continuous (shiftedBridgeRadius f i s) :=
  (((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun j => (f j).continuous.add continuous_const)).norm)

variable [CompactSpace J] [Nonempty J]

def shiftedBridgeRadiusMin (f : Fin 3 → C(J, ℝ)) (i : Fin 3) (s : ℝ) : ℝ :=
  sInf (range (shiftedBridgeRadius f i s))

private theorem shiftedBridgeRadiusMin_attains (f : Fin 3 → C(J, ℝ)) (i : Fin 3) (s : ℝ) :
    ∃ x, shiftedBridgeRadius f i s x = shiftedBridgeRadiusMin f i s :=
  (isCompact_range (continuous_shiftedBridgeRadius f i s)).sInf_mem (range_nonempty _)

omit [Nonempty J] in
private theorem shiftedBridgeRadiusMin_le (f : Fin 3 → C(J, ℝ)) (i : Fin 3) (s : ℝ) (x : J) :
    shiftedBridgeRadiusMin f i s ≤ shiftedBridgeRadius f i s x :=
  csInf_le (isCompact_range (continuous_shiftedBridgeRadius f i s)).bddBelow (mem_range_self _)

omit [CompactSpace J] [Nonempty J] in
private theorem shiftedBridgeRadius_lt_of_sq_coord {f : Fin 3 → C(J, ℝ)} {i : Fin 3}
    {s t : ℝ} {x : J} (h : (f i x+s)^2 < (f i x+t)^2) :
    shiftedBridgeRadius f i s x < shiftedBridgeRadius f i t x := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = i
    · subst j
      simpa using h.le
    · simp [hj]
  · exact ⟨i, Finset.mem_univ i, by simpa using h⟩

/-- On a positive coordinate-sign fiber, the minimum radius is strictly
increasing in the scalar displacement. -/
theorem shiftedBridgeRadiusMin_strictMonoOn_pos (f : Fin 3 → C(J, ℝ)) (i : Fin 3) :
    StrictMonoOn (shiftedBridgeRadiusMin f i) {s | ∀ x, 0 < f i x + s} := by
  intro s hs t ht hst
  obtain ⟨x, hx⟩ := shiftedBridgeRadiusMin_attains f i t
  have hdiff := mul_pos (sub_pos.mpr hst) (add_pos (hs x) (ht x))
  have hSquare : (f i x+s)^2 < (f i x+t)^2 := by linarith only [show
      (t-s) * ((f i x+s)+(f i x+t)) = (f i x+t)^2 - (f i x+s)^2 by ring, hdiff]
  exact (shiftedBridgeRadiusMin_le f i s x).trans_lt
    ((shiftedBridgeRadius_lt_of_sq_coord hSquare).trans_eq hx)

/-- On a negative coordinate-sign fiber, the minimum radius is strictly
decreasing in the scalar displacement. -/
theorem shiftedBridgeRadiusMin_strictAntiOn_neg (f : Fin 3 → C(J, ℝ)) (i : Fin 3) :
    StrictAntiOn (shiftedBridgeRadiusMin f i) {s | ∀ x, f i x + s < 0} := by
  intro s hs t ht hst
  obtain ⟨x, hx⟩ := shiftedBridgeRadiusMin_attains f i s
  have hdiff := mul_neg_of_pos_of_neg (sub_pos.mpr hst) (add_neg (hs x) (ht x))
  have hSquare : (f i x+t)^2 < (f i x+s)^2 := by linarith only [show
      (t-s) * ((f i x+s)+(f i x+t)) = (f i x+t)^2 - (f i x+s)^2 by ring, hdiff]
  exact (shiftedBridgeRadiusMin_le f i t x).trans_lt
    ((shiftedBridgeRadius_lt_of_sq_coord hSquare).trans_eq hx)


section Measurable

variable [SecondCountableTopology J]

/-- The compact minimum is a Borel function of the original coordinate
paths and the scalar displacement. -/
theorem measurable_shiftedBridgeRadiusMin (i : Fin 3) :
    Measurable (fun p : (Fin 3 → C(J, ℝ)) × ℝ => shiftedBridgeRadiusMin p.1 i p.2) := by
  obtain ⟨D, hD, hdense⟩ := exists_countable_dense (α := J)
  let _ : Countable D := hD.to_subtype
  have hm (x : J) :
      Measurable (fun p : (Fin 3 → C(J, ℝ)) × ℝ => shiftedBridgeRadius p.1 i p.2 x) := by
    unfold shiftedBridgeRadius
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).norm.measurable.comp
    apply measurable_pi_iff.mpr
    intro j
    apply ((ContinuousMap.measurable_eval x).comp
      ((measurable_pi_apply j).comp measurable_fst)).add
    by_cases hji : j = i
    · simpa [hji] using (measurable_snd : Measurable (Prod.snd :
        ((Fin 3 → C(J, ℝ)) × ℝ) → ℝ))
    · simp [hji]
  apply measurable_of_Iio
  intro a
  change MeasurableSet {p : (Fin 3 → C(J, ℝ)) × ℝ | shiftedBridgeRadiusMin p.1 i p.2 < a}
  have hEq : {p : (Fin 3 → C(J, ℝ)) × ℝ | shiftedBridgeRadiusMin p.1 i p.2 < a} =
      ⋃ x : D, {p : (Fin 3 → C(J, ℝ)) × ℝ | shiftedBridgeRadius p.1 i p.2 x < a} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hp
      let U := {x : J | shiftedBridgeRadius p.1 i p.2 x < a}
      have hOpen : IsOpen U := isOpen_lt (continuous_shiftedBridgeRadius p.1 i p.2) continuous_const
      obtain ⟨x, hx⟩ := shiftedBridgeRadiusMin_attains p.1 i p.2
      have hNonempty : U.Nonempty := ⟨x, hx.trans_lt hp⟩
      obtain ⟨y, hyD, hyU⟩ := hdense.exists_mem_open hOpen hNonempty
      exact ⟨⟨y, hyD⟩, hyU⟩
    · rintro ⟨x, hx⟩
      exact (shiftedBridgeRadiusMin_le p.1 i p.2 x).trans_lt hx
  rw [hEq]
  exact MeasurableSet.iUnion fun x => measurableSet_lt (hm x) measurable_const

end Measurable

end WP.V5.Brownian.TangentCoding
