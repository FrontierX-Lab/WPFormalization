import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.FiniteCells

/-! Dependence on the incoming angle for a weighted ordinary tree cell. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

open CyclicReroot CoefficientRoot

theorem measurable_unitTerm {Ω : Type} [MeasurableSpace Ω] {θ : Ω → ℝ} (hθ : Measurable θ)
    (s : Shape) (A : Ω → FiniteTree → ℝ≥0∞) (hA : Measurable (uncurry A)) :
    Measurable (fun w => unitTerm (θ w) s (A w)) := by
  simp only [unitTerm, chamber,
    ← lintegral_indicator (measurable_domain _ _ _)]
  have : SigmaFinite (angleVolume s) := by unfold angleVolume; infer_instance
  apply measurable_const.mul
  apply Measurable.lintegral_prod_right
  let D := {p : Ω × Coordinates s | StrictAdmissible (θ p.1) s p.2}
  have hD : MeasurableSet D := (measurableSet_strictAdmissible_joint s).preimage
    ((hθ.comp measurable_fst).prodMk measurable_snd)
  have hf : Measurable (fun p : Ω × Coordinates s => A p.1 ⟨s,p.2⟩) :=
    hA.comp (measurable_fst.prodMk ((WP.V5.BC.measurable_sigma_inclusion s).comp measurable_snd))
  exact hf.indicator hD

theorem measurable_joinTerm (l r : Shape)
    (A : FiniteTree → ℝ≥0∞) (hA : Measurable A) :
    Measurable (fun z : Angle =>
      unitTerm z.1 l (fun a => unitTerm z.2 r (fun b => A (joinTrees z a b)))) := by
  apply measurable_unitTerm measurable_fst
  apply measurable_unitTerm (A := fun p b => A (joinTrees p.1 p.2 b)) measurable_fst.snd
  exact hA.comp (measurable_joinTrees.comp
    (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst)))

end WP.V5.Brownian.BC.P0AuthorRebase
