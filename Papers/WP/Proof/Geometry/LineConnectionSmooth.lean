import Papers.WP.Proof.Geometry.LineConnectionTensor
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section
open scoped ContDiff Manifold Topology
namespace WP.Geometry.LineConnection
open ProjectiveNodal ProjectiveLineBundle FubiniStudy Bundle Set

/-- Pull back the derivative of the actual global chart frame by the genuine
base chart map, then take the genuine line coordinate. -/
def connectionChartLinear (D : Connection) (i : Bool) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (realHyperplaneFiberEquiv i (pointPatch i z) (pointPatch_mem_lineChart i z)).toContinuousLinearMap.comp
    ((D (globalFrame i) (pointPatch i z)).comp
      (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z))

theorem hyperplaneCoefficient_real_smoothOn (i : Bool) :
    ContMDiffOn (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel)) 𝓘(ℝ,ℂ) ∞
      (hyperplaneChartCoefficient i) {q : HyperplaneTotal | q.proj ∈ (lineChart i).source} := by
  have hfull : ContMDiffOn (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel)) ∞ (hyperplaneTrivialization i)
      (hyperplaneTrivialization i).source :=
    (hyperplaneTrivialization i).contMDiffOn (IB := projectiveRealModel) (n := ∞)
  have hsnd : ContMDiffOn (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel)) 𝓘(ℝ,hyperplaneModel) ∞
      (fun q : HyperplaneTotal => ((hyperplaneTrivialization i) q).2)
      (hyperplaneTrivialization i).source := fun q hq => (hfull q hq).snd
  let L : hyperplaneModel →L[ℝ] ℂ := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ
  exact (L.contMDiff.comp_contMDiffOn hsnd).mono (fun q hq => by
    change q.proj ∈ (hyperplaneTrivialization i).baseSet
    simpa only [hyperplaneTrivialization_baseSet, Set.mem_ofPred_eq] using hq)

theorem pointPatch_tangent_constant_smooth (i : Bool) (v : ℂ) :
    ContMDiff 𝓘(ℝ,ℂ) projectiveRealModel.tangent ∞
      (fun z => (⟨pointPatch i z,
        mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z v⟩ : TangentBundle projectiveRealModel PLine)) := by
  have hc : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ).tangent ∞
      (fun z : ℂ => (⟨z,v⟩ : TangentBundle 𝓘(ℝ,ℂ) ℂ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  exact ((pointPatch_real_smooth i).contMDiff_tangentMap (m := ∞) (by simp)).comp hc

theorem connection_on_globalFrame_smooth (D : Connection)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (i : Bool) :
    ContMDiff projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,ℂ →L[ℝ] hyperplaneModel)) ∞
      (fun p => (⟨p,D (globalFrame i) p⟩ :
        TotalSpace (ℂ →L[ℝ] hyperplaneModel)
          (fun p => TangentSpace projectiveRealModel p →L[ℝ] HyperplaneFiber p))) := by
  have h := CovariantDerivative.ContMDiffCovariantDerivative.contMDiff (cov := D) (k := ∞)
  have hs : ContMDiffOn projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (∞ + 1 : ℕ∞ω) (fun p => (⟨p,globalFrame i p⟩ : HyperplaneTotal)) Set.univ := by
    simpa using (globalFrame_smooth i).contMDiffOn
  exact contMDiffOn_univ.mp (h.contMDiff hs)

theorem connectionChartLinear_smooth (D : Connection)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞] (i : Bool) :
    ContDiff ℝ ∞ (connectionChartLinear D i) := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  have hD := (connection_on_globalFrame_smooth D i).comp (pointPatch_real_smooth i)
  have hv := pointPatch_tangent_constant_smooth i v
  have happly := hD.clm_bundle_apply hv
  have hc := (hyperplaneCoefficient_real_smoothOn i).comp (happly.contMDiffOn (s := Set.univ))
    (fun z _ => pointPatch_mem_lineChart i z)
  have hh := (contMDiffOn_univ.mp hc).contDiff
  convert hh using 1
  funext z
  exact (hyperplaneChartCoefficient_eq i
    ⟨pointPatch i z,D (globalFrame i) (pointPatch i z)
      (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z v)⟩
    (pointPatch_mem_lineChart i z)).symm

def differenceChartLinear (D E : Connection) (i : Bool) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  connectionChartLinear D i z - connectionChartLinear E i z

theorem differenceChartLinear_smooth (D E : Connection)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞] (i : Bool) :
    ContDiff ℝ ∞ (differenceChartLinear D E i) :=
  (connectionChartLinear_smooth D i).sub (connectionChartLinear_smooth E i)

theorem differenceChartLinear_actual_pullback (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E) (i : Bool) (z : ℂ) :
    differenceChartLinear D E i z = (scalarDifference D E (pointPatch i z)).comp
      (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z) := by
  rw [scalarDifference_eq_frame D E hD hE i _ (pointPatch_mem_lineChart i z)]
  apply ContinuousLinearMap.ext
  intro v
  change hyperplaneFiberEquiv i _ _ (D (globalFrame i) _ _) -
    hyperplaneFiberEquiv i _ _ (E (globalFrame i) _ _) =
      hyperplaneFiberEquiv i _ _ (endomorphismDifference D E _ (globalFrame i _) _)
  rw [endomorphismDifference_section D E (globalFrame i) _
    ((globalFrame_smooth i).mdifferentiableAt (by simp))]
  exact ((hyperplaneFiberEquiv i _ _).map_sub _ _).symm

end WP.Geometry.LineConnection
