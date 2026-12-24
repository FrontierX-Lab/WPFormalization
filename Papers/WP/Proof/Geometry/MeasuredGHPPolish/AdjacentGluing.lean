import Papers.WP.Proof.Geometry.CompactGHPMetric.Transport

/-! The consecutive compatible sum metrics are realized simultaneously
by isometries into one complete ambient space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric MeasureTheory GromovHausdorff

namespace WP.V5.MeasuredGeometry.PolishConstruction

attribute [local instance] AuxGluingStruct.metric

variable (X : ℕ → CompactPointedMeasured)
variable (m : ∀ n, MetricSpace (X n ⊕ X (n + 1)))
variable (hm : ∀ n, CompatibleSumMetric (X n).toPointedMeasured (X (n + 1)).toPointedMeasured (m n))

private def adjacentTower : ∀ n, AuxGluingStruct (X n)
  | 0 => default
  | n + 1 =>
    let : Nonempty (X n) := ⟨(X n).root⟩
    let V := adjacentTower n
    let : MetricSpace (X n ⊕ X (n + 1)) := m n
    let l : X n → X n ⊕ X (n + 1) := Sum.inl
    let r : X (n + 1) → X n ⊕ X (n + 1) := Sum.inr
    let hl : Isometry l := (hm n).1
    let hr : Isometry r := (hm n).2
    { Space := GlueSpace V.isom hl
      metric := inferInstance
      embed := toGlueR V.isom hl ∘ r
      isom := (toGlueR_isometry _ _).comp hr }

include hm in
/-- The complete ambient preserves every consecutive pair's original
root distance, Hausdorff distance and finite-measure Prokhorov cost. -/
theorem exists_simultaneous_adjacent_gluing :
    ∃ (Z : Type) (mZ : MetricSpace Z),
      letI := mZ
      letI : MeasurableSpace Z := borel Z
      CompleteSpace Z ∧ ∃ e : ∀ n, X n → Z,
        (∀ n, Isometry (e n)) ∧ ∀ n,
        ambientCompactGHPCost (X n) (X (n + 1)) (e n) (e (n + 1)) =
          commonAmbientGHPCost (X n).toPointedMeasured (X (n + 1)).toPointedMeasured (m n) := by
  let : ∀ n, Nonempty (X n) := fun n => ⟨(X n).root⟩
  let : ∀ n, MetricSpace (X n ⊕ X (n + 1)) := m
  let Y := adjacentTower X m hm
  have hL (n : ℕ) : Isometry (Sum.inl : X n → X n ⊕ X (n + 1)) := (hm n).1
  have E (n : ℕ) : GlueSpace (Y n).isom (hL n) = (Y (n + 1)).Space := rfl
  let c (n : ℕ) := cast (E n)
  have hc (n : ℕ) : Isometry (c n) := fun _ _ => rfl
  let f (n : ℕ) : (Y n).Space → (Y (n + 1)).Space :=
    c n ∘ toGlueL (Y n).isom (hL n)
  have hIso (n : ℕ) : Isometry (f n) := (hc n).comp (toGlueL_isometry _ _)
  let Z₀ := Metric.InductiveLimit hIso
  let Z := UniformSpace.Completion Z₀
  let coeZ := ((↑) : Z₀ → Z)
  let Φ := toInductiveLimit hIso
  let e (n : ℕ) : X n → Z := coeZ ∘ Φ n ∘ (Y n).embed
  let j (n : ℕ) : X n ⊕ X (n + 1) → Z :=
    coeZ ∘ Φ n.succ ∘ c n ∘ toGlueR (Y n).isom (hL n)
  have he (n : ℕ) : Isometry (e n) :=
    UniformSpace.Completion.coe_isometry.comp ((toInductiveLimit_isometry _ _).comp (Y n).isom)
  have hj (n : ℕ) : Isometry (j n) :=
    UniformSpace.Completion.coe_isometry.comp
      ((toInductiveLimit_isometry _ _).comp ((hc n).comp (toGlueR_isometry _ _)))
  have hjL (n : ℕ) : e n = j n ∘ Sum.inl := by
    simp only [e, j, Φ]
    rw [← toInductiveLimit_commute hIso]
    simp only [f, ← toGlue_commute, Function.comp_assoc]
  have hjR (n : ℕ) : e (n + 1) = j n ∘ Sum.inr := rfl
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  refine ⟨Z, inferInstance, inferInstance, e, he, fun n => ?_⟩
  rw [hjL n, hjR n]
  exact (common_ambient_cost_eq_of_isometry (X n) (X (n + 1)) (m n) (hm n) (j n) (hj n)).symm

end WP.V5.MeasuredGeometry.PolishConstruction
