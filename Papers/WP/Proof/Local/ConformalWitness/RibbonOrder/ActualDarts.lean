import Papers.WP.Proof.Local.ConformalWitness.EdgeCharts.FiniteCover

/-! The actual four unit directions already occurring in the original root
chart, with their genuine edge/reversal labels. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.RibbonOrder

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops

/-- False is the original outgoing end; true is the actual inverse tail. -/
def dartElement (a : Fin 2 → PSL2) (d : Fin 2 × Bool) : PSL2 :=
  if d.2 then (a d.1)⁻¹ else a d.1

def dartDirection (a : Fin 2 → PSL2) (d : Fin 2 × Bool) : ℂ :=
  radialDirection (dartElement a d)

theorem dartVector_ne_zero {a : Fin 2 → PSL2} (ha : alternatingRays a) (d : Fin 2 × Bool) :
    radialVector (dartElement a d) ≠ 0 := by
  obtain ⟨i, b⟩ := d
  fin_cases i <;> cases b
  · exact ha.1
  · exact ha.2.1
  · exact ha.2.2.1
  · exact ha.2.2.2.1

theorem dartDirection_norm {a : Fin 2 → PSL2} (ha : alternatingRays a) (d : Fin 2 × Bool) :
    ‖dartDirection a d‖ = 1 := radialDirection_norm (dartVector_ne_zero ha d)

/-- Strict separation is on these SAME actual four directions; it excludes
all six coincidences, including coincidence within either opposite pair. -/
theorem dartDirection_injective {a : Fin 2 → PSL2} (ha : alternatingRays a) :
    Function.Injective (dartDirection a) := by
  have hs := ha.2.2.2.2
  have hAA : radialDirection (a 0) ≠ radialDirection (a 0)⁻¹ := by
    intro he
    rw [← he] at hs
    norm_num [complexCross] at hs
  have hAB : radialDirection (a 0) ≠ radialDirection (a 1) := by
    intro he
    rw [← he] at hs
    norm_num [complexCross] at hs
  have hABi : radialDirection (a 0) ≠ radialDirection (a 1)⁻¹ := by
    intro he
    rw [← he] at hs
    norm_num [complexCross] at hs
  have hAiB : radialDirection (a 0)⁻¹ ≠ radialDirection (a 1) := by
    intro he
    rw [← he] at hs
    have hz : complexCross (radialDirection (a 0)⁻¹ - radialDirection (a 0))
        (radialDirection (a 0)⁻¹ - radialDirection (a 0)) = 0 := by
      unfold complexCross
      ring
    rw [hz, zero_mul] at hs
    exact lt_irrefl 0 hs
  have hAiBi : radialDirection (a 0)⁻¹ ≠ radialDirection (a 1)⁻¹ := by
    intro he
    rw [← he] at hs
    have hz : complexCross (radialDirection (a 0)⁻¹ - radialDirection (a 0))
        (radialDirection (a 0)⁻¹ - radialDirection (a 0)) = 0 := by
      unfold complexCross
      ring
    rw [hz, mul_zero] at hs
    exact lt_irrefl 0 hs
  have hBB : radialDirection (a 1) ≠ radialDirection (a 1)⁻¹ := by
    intro he
    rw [← he] at hs
    exact not_lt_of_ge (mul_self_nonneg _) hs
  rintro ⟨i, b⟩ ⟨j, c⟩ he
  fin_cases i <;> fin_cases j <;> cases b <;> cases c
  all_goals dsimp only [dartDirection, dartElement] at he
  all_goals first
    | rfl
    | exact False.elim (hAA he)
    | exact False.elim (hAA he.symm)
    | exact False.elim (hAB he)
    | exact False.elim (hAB he.symm)
    | exact False.elim (hABi he)
    | exact False.elim (hABi he.symm)
    | exact False.elim (hAiB he)
    | exact False.elim (hAiB he.symm)
    | exact False.elim (hAiBi he)
    | exact False.elim (hAiBi he.symm)
    | exact False.elim (hBB he)
    | exact False.elim (hBB he.symm)

end WP.V5.Local.ConformalWitness.RibbonOrder
