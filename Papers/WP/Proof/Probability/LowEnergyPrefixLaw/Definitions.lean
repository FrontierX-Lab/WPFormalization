import Papers.WP.Proof.Critical.ModelEnergyGap.GapVoid
import Papers.WP.Proof.Probability.PointMeasureCountConvergence

noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.Stage1.PrefixLawCandidate
open Set Filter MeasureTheory WP.Probability
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology

/-- TYPE ONLY. Ordinary interval version of the joint-count criterion, with
no surface, intensity, Poisson, eigenvalue, moment or matching premise.
The actual state space is [0,1/4), not (0,1/4): the closed prefixes include
zero. Endpoints are positive continuity points of the target law. -/
def closedPrefixJointLawCriterion : Prop :=
  ∀ {Ω:ℕ→Type u} [∀n,MeasurableSpace (Ω n)]
    (μ:(n:ℕ)→Measure (Ω n))
    (Ξ:(n:ℕ)→Ω n→PointMeasure ActualOperator.LowEnergy),
    (∀ᶠn in atTop,IsProbabilityMeasure (μ n)) →
    (∀ᶠn in atTop,AEMeasurable (Ξ n) (μ n)) →
    ∀Q:ProbabilityMeasure (PointMeasure ActualOperator.LowEnergy),
    (∀(d:ℕ)(t:Fin d→Ioo (0:ℝ) (1/4)),
      (∀i,∀ᵐξ ∂(Q:Measure (PointMeasure ActualOperator.LowEnergy)),
        ξ.toMeasure {⟨(t i).val,⟨(t i).property.1.le,(t i).property.2⟩⟩}=0) →
      LawConverges μ
        (fun n ω i=>(Ξ n ω).count ActualOperator.LowEnergy
          (WP.V5.Stage1.ModelGap.lowPrefixWindow (t i).val (t i).property.2)) Q
        (fun (ξ:PointMeasure ActualOperator.LowEnergy) (i:Fin d)=>ξ.count ActualOperator.LowEnergy
          (WP.V5.Stage1.ModelGap.lowPrefixWindow (t i).val (t i).property.2))) →
    LawConverges μ Ξ Q id

end WP.V5.Stage1.PrefixLawCandidate
