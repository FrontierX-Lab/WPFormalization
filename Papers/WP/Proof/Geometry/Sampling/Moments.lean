import Papers.WP.Proof.Geometry.Sampling.Matrix

/-! Conditional anchor moments as genuine finite distance matrix tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.Sampling

open scoped BoundedContinuousFunction
variable {k : ℕ} {J : Type} [Fintype J]

abbrev Test (k : ℕ) := (SampledMatrix k × (Fin k → ℝ)) →ᵇ ℝ

def datum (X : PolishPointedProbability) (p : Fin k → X) (x : X) :
    SampledMatrix k × (Fin k → ℝ) :=
  (matrix X.root k p, fun i => dist (p i) x)

theorem datum_continuous (X : PolishPointedProbability) (k : ℕ) :
    Continuous (fun q : (Fin k → X) × X => datum X q.1 q.2) := by
  unfold datum
  exact ((matrix_continuous _ _).comp continuous_fst).prodMk (by fun_prop)

def feature (F : Test k) (X : PolishPointedProbability) (p : Fin k → X) : ℝ :=
  ∫ x, F (datum X p x) ∂X.measure

abbrev size (k : ℕ) (J : Type) [Fintype J] := Fintype.card (Fin k ⊕ J)

def project (e : Fin k ⊕ J ≃ Fin (size k J)) (j : J) :
    C(SampledMatrix (size k J), SampledMatrix k × (Fin k → ℝ)) :=
  let u := Option.map (fun i => e (Sum.inl i))
  ⟨fun m => (fun a => m (u a.1, u a.2), fun i => m (u (some i), some (e (Sum.inr j)))),
    by fun_prop⟩

def momentTest (F : J → Test k) : SampledMatrix (size k J) →ᵇ ℝ :=
  ∏ j, (F j).compContinuous (project (Fintype.equivFin _) j)

def joinSamples (X : PolishPointedProbability) :
    ((Fin k → X) × (J → X)) ≃ᵐ (Fin (size k J) → X) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ J => (X : Type))).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => (X : Type)) (Fintype.equivFin _))

theorem join_preserving (X : PolishPointedProbability) :
    MeasurePreserving (joinSamples (k := k) (J := J) X)
      ((sample X.measure k).prod (Measure.pi (fun _ : J => X.measure)))
      (sample X.measure (size k J)) := by
  exact (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin k ⊕ J => X.measure)).trans
    (measurePreserving_piCongrLeft (fun _ => X.measure) (Fintype.equivFin _))

theorem join_apply (X : PolishPointedProbability) (p : Fin k → X) (x : J → X)
    (a : Fin k ⊕ J) :
    joinSamples X (p, x) (Fintype.equivFin _ a) = Sum.elim p x a := by
  simp only [joinSamples, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  cases a <;> rfl

theorem project_join (X : PolishPointedProbability) (p : Fin k → X) (x : J → X) (j : J) :
    project (Fintype.equivFin _) j
      (finiteSampleMatrix X (size k J) (joinSamples X (p, x))) = datum X p (x j) := by
  refine Prod.ext ?_ ?_
  · funext q
    rcases q with ⟨a, b⟩
    cases a <;> cases b <;> simp [project, datum, matrix, finiteSampleMatrix, join_apply]
  · funext i
    simp [project, datum, finiteSampleMatrix, join_apply]

theorem integral_momentTest (X : PolishPointedProbability) (F : J → Test k) :
    (∫ m, momentTest F m ∂finiteSampleLaw X (size k J)) =
      ∫ p, ∏ j, feature (F j) X p ∂sample X.measure k := by
  let v := size k J
  let z := fun q : (Fin k → X) × (J → X) =>
    finiteSampleMatrix X v (joinSamples X q)
  have hz : Measurable z := (matrix_continuous X.root v).measurable.comp
    (joinSamples X).measurable
  have hm : finiteSampleLaw X v =
      ((sample X.measure k).prod (Measure.pi (fun _ : J => X.measure))).map z := by
    unfold finiteSampleLaw
    rw [show Measure.pi (fun _ : Fin v => X.measure) = _ from
      (join_preserving (J := J) (k := k) X).map_eq.symm]
    exact Measure.map_map (matrix_continuous X.root v).measurable (joinSamples X).measurable
  rw [hm, integral_map hz.aemeasurable (momentTest F).continuous.aestronglyMeasurable,
    integral_prod]
  · congr 1
    funext p
    simp only [momentTest, BoundedContinuousFunction.prod_apply,
      BoundedContinuousFunction.compContinuous_apply, z, v, project_join]
    exact integral_fintype_prod_eq_prod (μ := fun _ : J => X.measure)
      (fun j x => F j (datum X p x))
  · exact ((momentTest F).integrable _).comp_measurable hz

end WP.V5.MeasuredGeometry.Sampling
