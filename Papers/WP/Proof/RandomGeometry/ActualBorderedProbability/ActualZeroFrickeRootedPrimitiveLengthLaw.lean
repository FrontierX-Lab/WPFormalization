import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.PrimitiveLengthProcess
import Papers.WP.Proof.Local.SurfaceRooting.FrickeRootKernel
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSlice
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! An intrinsic common probability carrier on the original all-cusp
Fricke quotient, with the physical length process and its own physical root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.SurfaceRooting

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)

/-- The Borel root law at a marked representative uses its own actual
represented deck group, with cofinite evidence from the exact zero slice. -/
theorem actual_zeroFrickeRootLaw_toModuli (ρ : MarkedRepresentation P (fun _ => 0)) :
    let h := ((actualZeroSliceIdentification P).admissible_iff ρ.val).mp ρ.property
    zeroFrickeRootLaw P (actualZeroSliceIdentification P) (toModuli ρ) =
      surfaceFrameLaw ⟨markedImage ρ, h.cofinite⟩ := rfl

private def actualZeroFrickeFrameKernel : Kernel (Moduli P (fun _ => 0)) SurfaceGroup where
  toFun := zeroFrickeRootLaw P (actualZeroSliceIdentification P)
  measurable' := measurable_zeroFrickeRootLaw P (actualZeroSliceIdentification P)

private instance : IsMarkovKernel (actualZeroFrickeFrameKernel P) := by
  constructor
  intro x
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
  change IsProbabilityMeasure (zeroFrickeRootLaw P (actualZeroSliceIdentification P) (toModuli ρ))
  rw [actual_zeroFrickeRootLaw_toModuli]
  infer_instance

/-- The actual all-cusp WP measure is the only sampling measure. The
length point measure and the rooted surface use the same quotient point. -/
def actualZeroFrickeRootedPrimitiveLengthLaw (ν : Measure (Moduli P (fun _ => 0))) :
    Measure (Measure ℝ × SurfaceGroup) :=
  (((ν univ)⁻¹ • ν).compProd (actualZeroFrickeFrameKernel P)).map
    (fun p => (actualPrimitiveLengthMeasure P (fun _ => 0) p.1, p.2))

/-- The joint actual Fricke law has the exact primitive process and
area-and-angle Fricke marginals. No ambient WP realization is needed
once the original orbifold measure is available on this quotient. -/
theorem actual_zeroFrickeRootedPrimitiveLengthLaw_probability
    {g : ℕ} {D : ReferencePants R P g} {F : ClassicalFNCoordinates D (fun _ => 0)}
    {M : WPSource.GeometricMarkingGroup P} {B : InversePrecompositionAction P (fun _ => 0) M}
    {ν : Measure (Moduli P (fun _ => 0))} (O : OrbifoldMeasureCharts P F M B ν)
    (hFin : ν univ ≠ ⊤) :
    let μ := (ν univ)⁻¹ • ν
    let law := actualZeroFrickeRootedPrimitiveLengthLaw P ν
    IsProbabilityMeasure law ∧
      law.fst = μ.map (actualPrimitiveLengthMeasure P (fun _ => 0)) ∧
      law.snd = μ.bind (zeroFrickeRootLaw P (actualZeroSliceIdentification P)) := by
  intro μ law
  let : IsProbabilityMeasure μ := orbifoldMeasureCharts_normalized_probability O hFin
  let f := actualPrimitiveLengthMeasure P (fun _ => 0)
  let K := actualZeroFrickeFrameKernel P
  let t (p : Moduli P (fun _ => 0) × SurfaceGroup) := (f p.1, p.2)
  have hf : Measurable f := measurable_actualPrimitiveLengthMeasure P (fun _ => 0)
  have ht : Measurable t := (hf.comp measurable_fst).prodMk measurable_snd
  change IsProbabilityMeasure ((μ.compProd K).map t) ∧
    ((μ.compProd K).map t).fst = μ.map f ∧ ((μ.compProd K).map t).snd = _
  refine ⟨(Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst ht]
    change (μ.compProd K).map (f ∘ Prod.fst) = _
    rw [← Measure.map_map hf measurable_fst]
    change (μ.compProd K).fst.map f = _
    rw [Measure.fst_compProd]
  · rw [Measure.snd, Measure.map_map measurable_snd ht]
    change (μ.compProd K).snd = _
    exact Measure.snd_compProd μ K

end WP.V5.Local.BorderedWP
