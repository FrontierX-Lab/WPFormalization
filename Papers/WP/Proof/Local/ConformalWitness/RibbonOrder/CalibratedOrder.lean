import Papers.WP.Proof.Local.ConformalWitness.RibbonOrder.CircleCoordinate

/-! Calibrate the geometric four-dart circle order using an actual punctured
circle homeomorphism, rather than assigning an abstract permutation. -/

noncomputable section
open Set Topology
open scoped ComplexConjugate

namespace WP.V5.Local.ConformalWitness.RibbonOrder

open WP.V5.Local.ConformalWitness.BasedLoops

abbrev PuncturedAt (p : Circle) := {z : Circle // z ≠ p}

def rotateToNorth (p : Circle) : PuncturedAt p ≃ₜ PuncturedCircle :=
  (Homeomorph.mulLeft p⁻¹).subtype (fun z => by
    change z ≠ p ↔ p⁻¹ * z ≠ 1
    constructor
    · intro hz he
      apply hz
      have hm := congrArg (fun w : Circle => p * w) he
      simpa only [mul_inv_cancel_left, mul_one] using hm
    · intro hz he
      apply hz
      rw [he]
      exact inv_mul_cancel p)

def poleCoordinateHomeomorph (p : Circle) : PuncturedAt p ≃ₜ ℝ :=
  (rotateToNorth p).trans circleCoordinateHomeomorph

theorem poleCoordinate_formula (p : Circle) (z : PuncturedAt p) :
    poleCoordinateHomeomorph p z =
      ((p⁻¹ * z.val : Circle) : ℂ).im / (1 - ((p⁻¹ * z.val : Circle) : ℂ).re) := rfl

theorem complexCross_mul (c u v : ℂ) :
    complexCross (c * u) (c * v) = Complex.normSq c * complexCross u v := by
  simp only [complexCross, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- The old strict signed-chord test is measured by this SAME actual circle
chart; the two denominator factors are strictly positive. -/
theorem circleCross_to_coord (p : Circle) (r z : PuncturedAt p) :
    complexCross ((r.val : ℂ) - (p : ℂ)) ((z.val : ℂ) - (p : ℂ)) =
      (1 - ((rotateToNorth p r).val : ℂ).re) *
      (1 - ((rotateToNorth p z).val : ℂ).re) *
      (poleCoordinateHomeomorph p r - poleCoordinateHomeomorph p z) := by
  have hp : ((p⁻¹ : Circle) : ℂ) * (p : ℂ) = 1 := by
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  have hr : ((p⁻¹ : Circle) : ℂ) * ((r.val : ℂ) - (p : ℂ)) =
      ((rotateToNorth p r).val : ℂ) - 1 := by
    rw [mul_sub, hp]
    rfl
  have hz : ((p⁻¹ : Circle) : ℂ) * ((z.val : ℂ) - (p : ℂ)) =
      ((rotateToNorth p z).val : ℂ) - 1 := by
    rw [mul_sub, hp]
    rfl
  have hmul := complexCross_mul ((p⁻¹ : Circle) : ℂ)
    ((r.val : ℂ) - (p : ℂ)) ((z.val : ℂ) - (p : ℂ))
  rw [hr, hz, Circle.normSq_coe, one_mul] at hmul
  rw [← hmul]
  change complexCross (((rotateToNorth p r).val : ℂ) - 1)
    (((rotateToNorth p z).val : ℂ) - 1) = _
  change _ = (1 - ((rotateToNorth p r).val : ℂ).re) *
    (1 - ((rotateToNorth p z).val : ℂ).re) *
    (circleCoord (rotateToNorth p r) - circleCoord (rotateToNorth p z))
  simp only [complexCross, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, sub_zero, circleCoord]
  field_simp [(circleCoord_den_pos (rotateToNorth p r)).ne',
    (circleCoord_den_pos (rotateToNorth p z)).ne']
  ring

/-- The actual normalized directions, now as points of the original circle. -/
def dartCircle (a : Fin 2 → WP.V5.Local.PSL2) (ha : alternatingRays a)
    (d : Fin 2 × Bool) : Circle :=
  ⟨dartDirection a d, mem_sphere_zero_iff_norm.mpr (dartDirection_norm ha d)⟩

theorem dartCircle_injective {a : Fin 2 → WP.V5.Local.PSL2} (ha : alternatingRays a) :
    Function.Injective (dartCircle a ha) := by
  intro d e he
  exact dartDirection_injective ha (congrArg (fun z : Circle => (z : ℂ)) he)

abbrev NonpoleDart := {d : Fin 2 × Bool // d ≠ (0, false)}

def inverseADart : NonpoleDart := ⟨(0, true), by decide⟩
def outgoingBDart : NonpoleDart := ⟨(1, false), by decide⟩
def inverseBDart : NonpoleDart := ⟨(1, true), by decide⟩

def nonpoleDartCircle (a : Fin 2 → WP.V5.Local.PSL2) (ha : alternatingRays a)
    (d : NonpoleDart) : PuncturedAt (dartCircle a ha (0, false)) :=
  ⟨dartCircle a ha d.val, fun h => d.property (dartCircle_injective ha h)⟩

def dartCoordinate (a : Fin 2 → WP.V5.Local.PSL2) (ha : alternatingRays a)
    (d : NonpoleDart) : ℝ :=
  poleCoordinateHomeomorph (dartCircle a ha (0, false)) (nonpoleDartCircle a ha d)

/-- The old geometric signed-chord screen yields literal betweenness of the
SAME three original directions in the actual punctured-circle chart. -/
theorem actual_pole_order {a : Fin 2 → WP.V5.Local.PSL2} (ha : alternatingRays a) :
    (dartCoordinate a ha outgoingBDart < dartCoordinate a ha inverseADart ∧
      dartCoordinate a ha inverseADart < dartCoordinate a ha inverseBDart) ∨
    (dartCoordinate a ha inverseBDart < dartCoordinate a ha inverseADart ∧
      dartCoordinate a ha inverseADart < dartCoordinate a ha outgoingBDart) := by
  let p := dartCircle a ha (0, false)
  let r := nonpoleDartCircle a ha inverseADart
  let b := nonpoleDartCircle a ha outgoingBDart
  let bi := nonpoleDartCircle a ha inverseBDart
  have hs : complexCross ((r.val : ℂ) - (p : ℂ)) ((b.val : ℂ) - (p : ℂ)) *
      complexCross ((r.val : ℂ) - (p : ℂ)) ((bi.val : ℂ) - (p : ℂ)) < 0 := ha.2.2.2.2
  rw [circleCross_to_coord p r b, circleCross_to_coord p r bi] at hs
  let dr := 1 - ((rotateToNorth p r).val : ℂ).re
  let db := 1 - ((rotateToNorth p b).val : ℂ).re
  let dbi := 1 - ((rotateToNorth p bi).val : ℂ).re
  have hfactor : 0 < (dr * db) * (dr * dbi) :=
    mul_pos (mul_pos (circleCoord_den_pos (rotateToNorth p r))
      (circleCoord_den_pos (rotateToNorth p b)))
      (mul_pos (circleCoord_den_pos (rotateToNorth p r))
        (circleCoord_den_pos (rotateToNorth p bi)))
  have hscaled : (dr * db) * (dr * dbi) *
      ((dartCoordinate a ha inverseADart - dartCoordinate a ha outgoingBDart) *
        (dartCoordinate a ha inverseADart - dartCoordinate a ha inverseBDart)) < 0 := by
    change (dr * db) * (dr * dbi) *
      ((poleCoordinateHomeomorph p r - poleCoordinateHomeomorph p b) *
        (poleCoordinateHomeomorph p r - poleCoordinateHomeomorph p bi)) < 0
    convert hs using 1
    ring
  have hprod : (dartCoordinate a ha inverseADart - dartCoordinate a ha outgoingBDart) *
      (dartCoordinate a ha inverseADart - dartCoordinate a ha inverseBDart) < 0 := by
    by_contra hn
    have hnon := mul_nonneg hfactor.le (le_of_not_gt hn)
    exact not_lt_of_ge hnon hscaled
  rcases mul_neg_iff.mp hprod with h | h
  all_goals first
    | (left; constructor <;> linarith [h.1, h.2])
    | (right; constructor <;> linarith [h.1, h.2])

/-- Fixed edge/reversal labels in one of the two geometric circle orders. -/
def fourDarts : Fin 4 ≃ (Fin 2 × Bool) where
  toFun i := ![(0, false), (1, false), (0, true), (1, true)] i
  invFun d := if d.1 = 0 then (if d.2 then 2 else 0) else (if d.2 then 3 else 1)
  left_inv i := by fin_cases i <;> decide
  right_inv d := by obtain ⟨i, b⟩ := d; fin_cases i <;> cases b <;> decide

def reversedFourDarts : Fin 4 ≃ (Fin 2 × Bool) :=
  fourDarts.trans (Equiv.swap (1, false) (1, true))

theorem fourDarts_opposite (i : Fin 4) :
    fourDarts (i + 2) = ((fourDarts i).1, !(fourDarts i).2) := by
  fin_cases i <;> decide

theorem reversedFourDarts_opposite (i : Fin 4) :
    reversedFourDarts (i + 2) = ((reversedFourDarts i).1, !(reversedFourDarts i).2) := by
  fin_cases i <;> decide

/-- This is a geometric enumeration of the ACTUAL four circle points:
the three nonpole points increase in a genuine circle chart. Opposite
indices are exactly original edge reversals, not a newly assigned pairing. -/
theorem exists_calibrated_enumeration {a : Fin 2 → WP.V5.Local.PSL2}
    (ha : alternatingRays a) :
    ∃ e : Fin 4 ≃ (Fin 2 × Bool), e 0 = (0, false) ∧ e 2 = (0, true) ∧
      ((e 1 = (1, false) ∧ e 3 = (1, true)) ∨
        (e 1 = (1, true) ∧ e 3 = (1, false))) ∧
      (∀ i, e (i + 2) = ((e i).1, !(e i).2)) ∧
      ∃ x y z : NonpoleDart, x.val = e 1 ∧ y.val = e 2 ∧ z.val = e 3 ∧
        dartCoordinate a ha x < dartCoordinate a ha y ∧
        dartCoordinate a ha y < dartCoordinate a ha z := by
  rcases actual_pole_order ha with h | h
  · exact ⟨fourDarts, rfl, rfl, Or.inl ⟨rfl, rfl⟩, fourDarts_opposite,
      outgoingBDart, inverseADart, inverseBDart, rfl, rfl, rfl, h.1, h.2⟩
  · exact ⟨reversedFourDarts, rfl, rfl, Or.inr ⟨rfl, rfl⟩, reversedFourDarts_opposite,
      inverseBDart, inverseADart, outgoingBDart, rfl, rfl, rfl, h.1, h.2⟩

end WP.V5.Local.ConformalWitness.RibbonOrder
