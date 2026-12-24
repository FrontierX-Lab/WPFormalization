import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.PrimitiveLengthProcess
import Papers.WP.Proof.Local.BorderedSource.SliceSource

/-! The physical point process on the original labelled WP measure, via
the exact fixed-length same-source moduli identification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedWP

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

/-- The observable on the original `G.Moduli`, using exactly its own
identified actual fixed-length holonomy quotient. -/
def originalWPPrimitiveLengthProcess (D : ClassicalBorderedTypeSource S)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) : G.Moduli g n L → Measure ℝ :=
  actualPrimitiveLengthMeasure S.referencePeripheral L ∘ (D.toOriginal L hL).symm

theorem measurable_originalWPPrimitiveLengthProcess (D : ClassicalBorderedTypeSource S)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Measurable (originalWPPrimitiveLengthProcess D L hL) :=
  (measurable_actualPrimitiveLengthMeasure S.referencePeripheral L).comp
    (D.toOriginal L hL).symm.measurable

/-- On the original WP probability, the actual physical point process
has exactly the law obtained from the literal finite-isotropy charts. -/
theorem actual_original_wp_primitive_length_process_probability
    (D : ClassicalBorderedTypeSource S) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    let ν := G.wpMeasure g n L
    let μ := D.family.measure L hL
    let f := actualPrimitiveLengthMeasure S.referencePeripheral L
    let p := ((ν univ)⁻¹ • ν).map (originalWPPrimitiveLengthProcess D L hL)
    IsProbabilityMeasure p ∧ p = ((μ univ)⁻¹ • μ).map f := by
  intro ν μ f p
  let e := D.toOriginal L hL
  have hmp := D.measure_preserving L hL
  have hm : μ univ = ν univ := by
    simpa only [preimage_univ] using hmp.measure_preimage (s := univ)
      MeasurableSet.univ.nullMeasurableSet
  have hFinite : μ univ ≠ ⊤ := hm.trans_ne (G.finite_volume g n L hs hL)
  have hProb := actual_primitive_length_process_probability S.referencePeripheral L
    (D.family.charts L hL) hFinite
  have hMap : Measure.map e ((μ univ)⁻¹ • μ) = (ν univ)⁻¹ • ν := by
    rw [Measure.map_smul _ e.measurable.aemeasurable, hm, hmp.map_eq]
  have hObs : Measurable (f ∘ e.symm) := measurable_originalWPPrimitiveLengthProcess D L hL
  have hComp : (f ∘ e.symm) ∘ e = f := by
    funext x
    exact congrArg f (e.symm_apply_apply x)
  have hLaw : p = ((μ univ)⁻¹ • μ).map f := by
    change Measure.map (f ∘ e.symm) ((ν univ)⁻¹ • ν) = _
    rw [← hMap, Measure.map_map hObs e.measurable, hComp]
  exact ⟨hLaw.symm ▸ hProb, hLaw⟩

end WP.V5.Local.BorderedSource
