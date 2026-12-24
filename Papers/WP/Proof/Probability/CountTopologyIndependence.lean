import Papers.WP.Proof.Probability.CountTopology
import Mathlib.Probability.Independence.Process.Basic

/-!
# Independence of actual point measures from finite basis-count vectors

The count coordinates generate the auxiliary wrapper's Borel sigma algebra.
Finite-dimensional independence gives independence of the entire coordinate
processes, hence of the wrappers, and finally of the same actual point measures
in the original vague-Borel space.
-/

noncomputable section

namespace WP.Probability

open MeasureTheory ProbabilityTheory Set
open scoped _root_.Topology

variable (E : Type*) [TopologicalSpace E] [MeasurableSpace E]

/-- The Borel sigma algebra of the count topology is exactly the pullback of
the countable product sigma algebra along the genuine count coordinates. -/
theorem countSpace_measurableSpace_eq_comap
    (R : Set (RelCompactBorelWindow E)) [Countable R] :
    (inferInstance : MeasurableSpace (PointMeasureCountSpace E R)) =
      (inferInstance : MeasurableSpace (R → ℕ)).comap (countSpaceCoordinates E R) := by
  change borel (PointMeasureCountSpace E R) = _
  rw [borel_comap, ← BorelSpace.measurable_eq (α := R → ℕ)]

/-- No injectivity or measurable-embedding premise is needed: the sigma algebra
is already the pullback along the count coordinates. -/
theorem countSpace_indepFun_iff_coordinates
    (R : Set (RelCompactBorelWindow E)) [Countable R]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → PointMeasureCountSpace E R) :
    IndepFun X Y μ ↔
      IndepFun (countSpaceCoordinates E R ∘ X) (countSpaceCoordinates E R ∘ Y) μ := by
  unfold IndepFun ProbabilityTheory.Kernel.IndepFun
  simp only [instMeasurableSpacePointMeasureCountSpace, borel_comap,
    ← BorelSpace.measurable_eq (α := R → ℕ), MeasurableSpace.comap_comp]

variable [BorelSpace E] [SecondCountableTopology E] [T2Space E] [LocallyCompactSpace E]

/-- Independence of all finite basis-window count vectors implies independence
of the actual point-measure-valued random variables with their original
vague-Borel measurable structures. -/
theorem pointMeasure_indepFun_of_basis_count_vectors
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → PointMeasure E) (hX : Measurable X) (hY : Measurable Y)
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R)
    (hcounts : ∀ (d e : ℕ) (B : Fin d → RelCompactBorelWindow E)
      (C : Fin e → RelCompactBorelWindow E),
      (∀ i, B i ∈ R) → (∀ j, C j ∈ R) →
      IndepFun (windowCountVector E B ∘ X) (windowCountVector E C ∘ Y) μ) :
    IndepFun X Y μ := by
  classical
  let : Countable R := hR.countable.to_subtype
  have hprocess : IndepFun (fun ω (B : R) => (X ω).count E B)
      (fun ω (C : R) => (Y ω).count E C) μ := by
    apply IndepFun.process_indepFun_process
      (fun B : R => (pointMeasure_vague_count_measurable B.val).comp hX)
      (fun C : R => (pointMeasure_vague_count_measurable C.val).comp hY)
    intro I J
    let B : Fin I.card → RelCompactBorelWindow E := fun i => (I.equivFin.symm i).val.val
    let C : Fin J.card → RelCompactBorelWindow E := fun j => (J.equivFin.symm j).val.val
    have hB (i) : B i ∈ R := (I.equivFin.symm i).val.property
    have hC (j) : C j ∈ R := (J.equivFin.symm j).val.property
    have h := hcounts I.card J.card B C hB hC
    have hI : Measurable (fun v : Fin I.card → ℕ => fun i : I => v (I.equivFin i)) :=
      Measurable.of_eval (fun i => measurable_pi_apply (I.equivFin i))
    have hJ : Measurable (fun v : Fin J.card → ℕ => fun j : J => v (J.equivFin j)) :=
      Measurable.of_eval (fun j => measurable_pi_apply (J.equivFin j))
    simpa only [Function.comp_def, windowCountVector, B, C, Equiv.symm_apply_apply] using
      h.comp hI hJ
  have haux : IndepFun (countSpaceOfVague E R ∘ X) (countSpaceOfVague E R ∘ Y) μ :=
    (countSpace_indepFun_iff_coordinates E R μ _ _).mpr hprocess
  simpa only [Function.comp_def, countSpaceToVague_ofVague] using
    haux.comp (measurable_countSpaceToVague E hR) (measurable_countSpaceToVague E hR)

end WP.Probability
