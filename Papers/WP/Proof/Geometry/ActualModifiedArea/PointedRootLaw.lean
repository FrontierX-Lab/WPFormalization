import Papers.WP.Proof.Geometry.ActualModifiedArea.RootMean
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The two actual finite root laws in (N.5). Both use one mapping from
the same filled source and root to the common observed state space. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

universe u v w z y

namespace WP.V5.Spectral.ModifiedArea
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Geometry.ConformalNormal

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) {n : ℕ} (hs : WP.Stable 0 n)
  {Ω : Type y} [MeasurableSpace Ω]

/-- Push forward the actual old-area measure on the filled carrier,
assigning zero mass to the added points. -/
def oldFilledRootKernel
    (S : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → Ω)
    (X : G.Moduli 0 n (fun _ => 0)) : Measure Ω :=
  let C := (W.typeData 0 n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledWPSphere W hs X) := borel _
  Measure.map (S X) (oldFilledMeasure C)

/-- Push forward the same filled surface with the actual new area. -/
def newFilledRootKernel
    (S : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → Ω)
    (X : G.Moduli 0 n (fun _ => 0)) : Measure Ω :=
  let C := (W.typeData 0 n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledWPSphere W hs X) := borel _
  Measure.map (S X) (areaMeasure (actualWeight C))

/-- The deterministic old area normalization gives exactly the original
old-area root law. -/
def oldFilledRootLaw (S : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → Ω) : Measure Ω :=
  (ENNReal.ofReal (2*Real.pi*((n:ℝ)-2)))⁻¹ •
    (wpProbability G 0 n).bind (oldFilledRootKernel W hs S)

/-- A single normalization by the total expectation of the new smooth
area gives exactly the area-biased new-area root law. -/
def newFilledRootLaw (S : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → Ω) : Measure Ω :=
  (∫⁻ X, wpModifiedArea W hs X ∂wpProbability G 0 n)⁻¹ •
    (wpProbability G 0 n).bind (newFilledRootKernel W hs S)

/-- The observed state is measurable in the genuine Borel structure on
each actual filled fiber. -/
def MeasurableFilledState
    (S : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → Ω) : Prop :=
  ∀ X,
    let C := (W.typeData 0 n hs).sourceCusps X
    let := C.discrete
    let := C.free
    let : MeasurableSpace (FilledWPSphere W hs X) := borel _
    Measurable (S X)

variable (S : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → Ω)
  (hS : MeasurableFilledState W hs S)

include hS
theorem old_filled_root_law_lintegral
    (hOld : AEMeasurable (oldFilledRootKernel W hs S) (wpProbability G 0 n))
    (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂oldFilledRootLaw W hs S) = (ENNReal.ofReal (2*Real.pi*((n:ℝ)-2)))⁻¹ *
      ∫⁻ X, oldRootTest W hs (fun X p => f (S X p)) X ∂wpProbability G 0 n := by
  rw [oldFilledRootLaw,lintegral_smul_measure,Measure.lintegral_bind hOld hf.aemeasurable]
  congr 1
  apply lintegral_congr
  intro X
  let C := (W.typeData 0 n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledWPSphere W hs X) := borel _
  exact lintegral_map hf (hS X)

theorem new_filled_root_law_lintegral
    (hNew : AEMeasurable (newFilledRootKernel W hs S) (wpProbability G 0 n))
    (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂newFilledRootLaw W hs S) =
      (∫⁻ X, wpModifiedArea W hs X ∂wpProbability G 0 n)⁻¹ *
        ∫⁻ X, newRootTest W hs (fun X p => f (S X p)) X ∂wpProbability G 0 n := by
  rw [newFilledRootLaw,lintegral_smul_measure,Measure.lintegral_bind hNew hf.aemeasurable]
  congr 1
  apply lintegral_congr
  intro X
  let C := (W.typeData 0 n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledWPSphere W hs X) := borel _
  exact lintegral_map hf (hS X)

theorem old_filled_root_law_isProbabilityMeasure (hn : 3 ≤ n)
    (hOld : AEMeasurable (oldFilledRootKernel W hs S) (wpProbability G 0 n)) :
    IsProbabilityMeasure (oldFilledRootLaw W hs S) := by
  let : IsProbabilityMeasure (wpProbability G 0 n) :=
    WP.V5.CoefficientsVolume.actual_wp_probability P G 0 n hs (by omega)
  let V := ENNReal.ofReal (2*Real.pi*((n:ℝ)-2))
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hV : 0 < V := ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (by linarith))
  have hOldMass (X : G.Moduli 0 n (fun _ => 0)) : oldFilledRootKernel W hs S X univ = V := by
    let C := (W.typeData 0 n hs).sourceCusps X
    let := C.discrete
    let := C.free
    let : MeasurableSpace (FilledWPSphere W hs X) := borel _
    change Measure.map (S X) (oldFilledMeasure C) univ = _
    rw [Measure.map_apply (hS X) MeasurableSet.univ, preimage_univ]
    exact wp_old_filled_mass W hs X
  constructor
  rw [oldFilledRootLaw,Measure.smul_apply,Measure.bind_apply MeasurableSet.univ hOld]
  simp_rw [hOldMass]
  rw [lintegral_const,measure_univ,mul_one]
  exact ENNReal.inv_mul_cancel hV.ne' ENNReal.ofReal_ne_top

variable (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (Slices : ClassicalBorderedSlices W)

include MI Slices in
theorem new_filled_root_law_isProbabilityMeasure (hn : 3 ≤ n)
    (hNew : AEMeasurable (newFilledRootKernel W hs S) (wpProbability G 0 n)) :
    IsProbabilityMeasure (newFilledRootLaw W hs S) := by
  let : IsProbabilityMeasure (wpProbability G 0 n) :=
    WP.V5.CoefficientsVolume.actual_wp_probability P G 0 n hs (by omega)
  obtain ⟨D,hD,hMean⟩ := wpModifiedArea_sphere_lintegral_bound W T MI Slices
  let E := ∫⁻ X, wpModifiedArea W hs X ∂wpProbability G 0 n
  have hE : E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hMean n hn hs)
  have hEpos : 0 < E := by
    have h := lintegral_mono (μ:=wpProbability G 0 n) (wp_modified_area_lower W hs)
    rw [lintegral_const,measure_univ,mul_one] at h
    exact (ENNReal.ofReal_pos.mpr (mul_pos capLowerMass_positive (by positivity))).trans_le h
  have hNewMass (X : G.Moduli 0 n (fun _ => 0)) :
      newFilledRootKernel W hs S X univ = wpModifiedArea W hs X := by
    let C := (W.typeData 0 n hs).sourceCusps X
    let := C.discrete
    let := C.free
    let : MeasurableSpace (FilledWPSphere W hs X) := borel _
    let : BorelSpace (FilledWPSphere W hs X) := ⟨rfl⟩
    change Measure.map (S X) (areaMeasure (actualWeight C)) univ = _
    rw [Measure.map_apply (hS X) MeasurableSet.univ,preimage_univ]
    rfl
  constructor
  rw [newFilledRootLaw,Measure.smul_apply,Measure.bind_apply MeasurableSet.univ hNew]
  simp_rw [hNewMass]
  exact ENNReal.inv_mul_cancel hEpos.ne' hE

omit hS in
include MI Slices in
/-- The original displayed bound (N.5) for the genuine WP-averaged
old- and new-area-root measures on ONE common space of observed states. -/
theorem wp_filled_root_law_domination :
    ∃ E : ℝ, 0 < E ∧ ∀ τ : ℝ, 0 ≤ τ → ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ hs : WP.Stable 0 n,
    ∀ (S : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → Ω),
    MeasurableFilledState W hs S →
    AEMeasurable (oldFilledRootKernel W hs S) (wpProbability G 0 n) →
    AEMeasurable (newFilledRootKernel W hs S) (wpProbability G 0 n) →
    ∀ f : Ω → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
      (∫⁻ x, f x ∂oldFilledRootLaw W hs S) ≤ ENNReal.ofReal B *
        (∫⁻ x, f x ∂newFilledRootLaw W hs S) + ENNReal.ofReal (E*Real.exp (-τ)) := by
  obtain ⟨E,hE,h⟩ := wp_filled_root_test_domination W T MI Slices
  refine ⟨E,hE,?_⟩
  intro τ hτ
  obtain ⟨B,hB,hdom⟩ := h τ hτ
  refine ⟨B,hB,?_⟩
  intro n hn hs S hS hOld hNew f hf hUnit
  rw [old_filled_root_law_lintegral W hs S hS hOld f hf,new_filled_root_law_lintegral W hs S hS hNew f hf]
  exact hdom n hn hs (fun X p => f (S X p)) (fun X p => hUnit (S X p))

end WP.V5.Spectral.ModifiedArea
