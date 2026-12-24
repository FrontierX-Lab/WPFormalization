import Papers.WP.Proof.Geometry.PointedSamplingAmbient

/-! Simultaneous isometric gluing, restricted to the closed separable union of the images. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Metric Set Function
open scoped Topology ENNReal NNReal

namespace WP.V5.MeasuredGeometry.Sampling

open TopologicalSpace GromovHausdorff

attribute [local instance] AuxGluingStruct.metric

variable (X : ℕ → PolishPointedProbability)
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
/-- Adapt the adjacent gluing tower to arbitrary complete, separable carriers.
Only the closure of the countably many embedded images is needed. -/
theorem adjacent_gluing :
    ∃ (Z : Type) (mZ : MetricSpace Z),
      letI := mZ
      letI : MeasurableSpace Z := borel Z
      CompleteSpace Z ∧ SecondCountableTopology Z ∧ ∃ e : ∀ n, X n → Z,
        (∀ n, Isometry (e n)) ∧ ∀ n,
        dist (e n (X n).root) (e (n + 1) (X (n + 1)).root) +
          levyProkhorovDist ((X n).measure.map (e n)) ((X (n + 1)).measure.map (e (n + 1))) =
            commonAmbientGPCost (X n).toPointedMeasured (X (n + 1)).toPointedMeasured (m n) := by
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
  let C := closure (⋃ n, range (e n))
  have hC : IsSeparable C := (isSeparable_iUnion.mpr fun n =>
    isSeparable_range (he n).continuous).closure
  let _ : SeparableSpace C := hC.separableSpace
  let _ : MeasurableSpace C := borel C
  let _ : BorelSpace C := ⟨rfl⟩
  let E' (n : ℕ) (x : X n) : C := ⟨e n x,subset_closure (mem_iUnion.mpr ⟨n,mem_range_self x⟩)⟩
  have hE' (n : ℕ) : Isometry (E' n) := fun x y => he n x y
  refine ⟨C,inferInstance,isClosed_closure.completeSpace_coe,inferInstance,E',hE',fun n => ?_⟩
  let J : X n ⊕ X (n + 1) → C := Sum.elim (E' n) (E' (n + 1))
  have hJ (x : X n ⊕ X (n + 1)) : (J x : Z) = j n x := by
    cases x with
    | inl x => exact congrFun (hjL n) x
    | inr y => exact congrFun (hjR n) y
  have hj' : Isometry J := by
    intro x y
    change edist (J x : Z) (J y : Z) = _
    rw [hJ,hJ]
    exact hj n x y
  exact (sum_cost (X n) (X (n + 1)) (m n) (hm n) J hj').symm

end WP.V5.MeasuredGeometry.Sampling
