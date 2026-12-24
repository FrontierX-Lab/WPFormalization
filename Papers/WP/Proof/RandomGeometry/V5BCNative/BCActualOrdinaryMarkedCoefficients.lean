import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedWordLaw

/-! The joint marked offspring law uses the original size and color sectors
of the same Budd–Curien angular cut-root coefficients. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot CutRootComparison
open WP.V5.Brownian.BC.Geometry

/-- The actual arity-and-red-mark mass is its original angular color/degree
coefficient times the original Boltzmann weight for that sector. -/
theorem ordinaryMarkedOffspringWeight_eq_color_coefficient (k e : ℕ) :
    ordinaryMarkedOffspringWeight (k, e) =
      ENNReal.ofReal (xiCrit ^ e * ordinaryQ ^ (((k + 1 : ℕ) : ℤ) - 2)) *
        rawBlobCoefficient e (k + 1) := by
  classical
  let C := colorDegreeSet e (k + 1)
  have hCut : cutRootMeasure C = rootPatchMeasure C := by
    rw [cutRootMeasure, Measure.restrict_apply (measurableSet_colorDegreeSet e (k + 1)),
      inter_eq_left.mpr]
    exact fun _ h => h.2.2
  have hSector := rootPatchMeasure_colorDegreeSet e (k + 1)
  rw [← hSector, ← hCut]
  change ordinaryMarkedOffspringWeight (k, e) = cutRootMeasure
    {d | blackPorts d.1 = k + 1 ∧ redBit d.1 = e ∧ ¬ RootPortRed d.1}
  rw [cutRootMeasure_shapeEvent (fun b => blackPorts b = k + 1 ∧
    redBit b = e ∧ ¬ RootPortRed b), ordinaryMarkedOffspringWeight]
  apply tsum_congr
  intro p
  have hTag : ¬ RootPortRed (ordinaryRootTagPatch p) := by
    obtain ⟨s, red⟩ := p
    cases red <;> simp [ordinaryRootTagPatch, RootPortRed]
  have hArity : (ordinaryRootDegreeMark p).1 = k ↔ blackPorts (ordinaryRootTagPatch p) = k + 1 := by
    change (ordinaryRootBlackOrder p).length = k ↔ _
    rw [ordinaryRootBlackOrder_length]
    have hPos := blackPorts_pos (ordinaryRootTagPatch p)
    omega
  have hMark : ordinaryRootDegreeMark p = (k, e) ↔
      blackPorts (ordinaryRootTagPatch p) = k + 1 ∧ redBit (ordinaryRootTagPatch p) = e ∧
        ¬ RootPortRed (ordinaryRootTagPatch p) := by
    rw [Prod.ext_iff, hArity]
    exact ⟨fun h => ⟨h.1, h.2, hTag⟩, fun h => ⟨h.1, h.2.1⟩⟩
  by_cases hp : ordinaryRootDegreeMark p = (k, e)
  · rw [ite_eq_left hp, ite_eq_left (hMark.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hMark.mpr h))]

/-- The fixed marked vertex weights are all finite. -/
theorem ordinaryMarkedOffspringWeight_ne_top (k e : ℕ) :
    ordinaryMarkedOffspringWeight (k, e) ≠ ∞ := by
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  rw [← actualBCMarkedOffspring_atom]
  exact measure_ne_top _ _

end WP.V5.Brownian.BC.OrdinaryOffspring
