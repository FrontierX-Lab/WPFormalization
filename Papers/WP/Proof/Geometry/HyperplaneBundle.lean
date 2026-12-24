import Papers.WP.Proof.Geometry.TautologicalAnalytic
import Mathlib.Analysis.Normed.Operator.Mul

noncomputable section
namespace WP.Geometry.ProjectiveLineBundle
open WP.Geometry.ProjectiveNodal Bundle Set Topology
open scoped Manifold ContDiff

/-- The hyperplane line O(1) is the actual complex continuous dual of the
represented line in C². -/
abbrev HyperplaneFiber (p : PLine) := TautologicalFiber p →L[ℂ] Bundle.Trivial PLine ℂ p

abbrev HyperplaneTotal := TotalSpace (ℂ →L[ℂ] ℂ) HyperplaneFiber

instance hyperplaneTotalTopology : TopologicalSpace HyperplaneTotal :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℂ)
    ℂ TautologicalFiber ℂ (Bundle.Trivial PLine ℂ)

instance hyperplaneFiberBundle : FiberBundle (ℂ →L[ℂ] ℂ) HyperplaneFiber := inferInstance
instance hyperplaneVectorBundle : VectorBundle ℂ (ℂ →L[ℂ] ℂ) HyperplaneFiber := inferInstance
instance hyperplaneAnalyticBundle : ContMDiffVectorBundle ω (ℂ →L[ℂ] ℂ) HyperplaneFiber 𝓘(ℂ) :=
  inferInstance

def hyperplaneFiberEquiv (i : Bool) (p : PLine) (hp : p∈(lineChart i).source) :
    HyperplaneFiber p ≃L[ℂ] ℂ :=
  ((fiberEquiv i p hp).arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)).trans
    ContinuousLinearMap.toSpanSingletonCLE.symm

@[simp] theorem hyperplaneFiberEquiv_apply (i : Bool) (p : PLine)
    (hp : p∈(lineChart i).source) (v : HyperplaneFiber p) :
    hyperplaneFiberEquiv i p hp v=v ((fiberEquiv i p hp).symm 1) := rfl

@[simp] theorem hyperplaneFiberEquiv_symm_apply (i : Bool) (p : PLine)
    (hp : p∈(lineChart i).source) (c : ℂ) (v : TautologicalFiber p) :
    (hyperplaneFiberEquiv i p hp).symm c v=fiberCoordinate i p v*c := rfl

theorem hyperplane_finrank (p : PLine) : Module.finrank ℂ (HyperplaneFiber p)=1 := by
  obtain ⟨i,hi⟩ := exists_lineChart p
  exact (hyperplaneFiberEquiv i p hi).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)

end WP.Geometry.ProjectiveLineBundle
