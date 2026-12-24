import Papers.WP.Proof.Spectral.Joint.MeasurableCoreProjectedTests
import Papers.WP.Proof.Spectral.Joint.MeasurableCoreSpectrum

/-! Spectral measure of the projections of a countable family of continuous
linear functionals. Only evaluations on the measurable core are used. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Joint
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.Representation
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {group : Ω → SurfaceGroup}

namespace MeasurableCore
open PartialSpectral ActualOperator

variable {F : LiftedFamily group} (R : MeasurableCore F)


variable {ι : Type*}

def projectedBandSpace (F : LiftedFamily group)
    (V : ∀ X, ι → ActualOperator.H (F.lift X).group →L[ℂ] ℂ)
    (X : Ω) (x : ℝ) : Submodule ℂ (ActualOperator.H (F.lift X).group) :=
  projectedSpan (laplacian _ (F.graph X)) (laplacian_selfAdjoint _ (F.graph X)) x
    (fun j => (InnerProductSpace.toDual ℂ _).symm (V X j))

def projectedLowMeasure (F : LiftedFamily group)
    (V : ∀ X, ι → ActualOperator.H (F.lift X).group →L[ℂ] ℂ) (X : Ω) : Measure LowEnergy :=
  Measure.sum fun lam => if 0 < lam.val then
    extendedDimension (projectedBandSpace F V X lam.val) • Measure.dirac lam else 0

omit [MeasurableSpace Ω] in
theorem projectedBandSpace_le (F : LiftedFamily group)
    (V : ∀ X, ι → ActualOperator.H (F.lift X).group →L[ℂ] ℂ) (X : Ω) (x : ℝ) :
    projectedBandSpace F V X x ≤ eigenspace (laplacian _ (F.graph X)) x := by
  let := eigenspace_projectable _ (laplacian_selfAdjoint _ (F.graph X)) x
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact Submodule.starProjection_apply_mem _ _

variable [Countable ι] (V : ∀ X, ι → ActualOperator.H (F.lift X).group →L[ℂ] ℂ)
  (hV : ∀ j i, Measurable (fun X => V X j (R.sample X i).1))

include hV in
theorem measurable_projected_dimension :
    Measurable (fun p : Ω × ℝ => extendedDimension (projectedBandSpace F V p.1 p.2)) := by
  apply R.measurable_projected_multiplicity
    (fun X j => (InnerProductSpace.toDual ℂ _).symm (V X j))
  intro j i
  simp only [InnerProductSpace.toDual_symm_apply]
  exact hV j i

include hV in
theorem measurable_projected_low (B : Set LowEnergy) (hB : MeasurableSet B) :
    Measurable (fun X => projectedLowMeasure F V X B) := by
  apply measurable_selected_sum B hB _ (R.measurable_projected_dimension V hV)
    (energySeq F) R.measurable_energySeq
  intro X e hp hn
  apply exists_energySeq (F := F) X e hp
  intro hb
  apply hn
  have he : projectedBandSpace F V X e.val = ⊥ :=
    le_bot_iff.mp ((projectedBandSpace_le F V X e.val).trans_eq hb)
  change extendedDimension (projectedBandSpace F V X e.val) = 0
  rw [he, WP.V5.Spectral.FunnelSmallSpectrumProof.extendedDimension_bot]

end MeasurableCore
end WP.V5.Task2.CriticalMoving.Joint
