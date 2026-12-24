import Papers.WP.Proof.Geometry.OnePointComplexAtlas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.Basic

noncomputable section
namespace WP.Geometry.ProjectiveLineBundle
open WP.Geometry.ProjectiveNodal OnePoint Set Topology
open OnePointMobiusTopology

/-- The actual line in C² represented by a point of the original projective line. -/
def tautologicalLine (p : PLine) : Submodule ℂ (ℂ × ℂ) :=
  p.elim (Submodule.span ℂ {(1,0)}) (fun z => Submodule.span ℂ {(z,1)})

@[simp] theorem tautologicalLine_finite (z : ℂ) :
    tautologicalLine (z:PLine)=Submodule.span ℂ {(z,1)} := rfl

@[simp] theorem tautologicalLine_infinity :
    tautologicalLine (∞:PLine)=Submodule.span ℂ {(1,0)} := rfl

def patchVector (i : Bool) (z : ℂ) : ℂ × ℂ := if i then (1,z) else (z,1)

theorem patchVector_ne_zero (i : Bool) (z : ℂ) : patchVector i z≠0 := by
  cases i <;> simp [patchVector,Prod.ext_iff]

theorem tautologicalLine_pointPatch (i : Bool) (z : ℂ) :
    tautologicalLine (pointPatch i z)=Submodule.span ℂ {patchVector i z} := by
  cases i
  · rfl
  · by_cases hz : z=0
    · subst z
      simp [pointPatch,patchVector]
    · change tautologicalLine (reciprocal (z:PLine))=Submodule.span ℂ {(1,z)}
      rw [reciprocal_coe z hz,tautologicalLine_finite]
      have he : (z⁻¹,1)=z⁻¹ • ((1,z):ℂ × ℂ) := by simp [hz]
      rw [he,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hz))]

theorem tautologicalLine_on_chart (i : Bool) (p : PLine) (hp : p∈(lineChart i).source) :
    tautologicalLine p=Submodule.span ℂ {patchVector i (lineChart i p)} := by
  have he : pointPatch i (lineChart i p)=p := (lineChart i).left_inv hp
  rw [← tautologicalLine_pointPatch,he]

abbrev TautologicalFiber (p : PLine) : Type := tautologicalLine p

def fiberCoordinate (i : Bool) (p : PLine) (v : TautologicalFiber p) : ℂ :=
  if i then v.val.1 else v.val.2

def fiberLinearEquiv (i : Bool) (p : PLine) (hp : p∈(lineChart i).source) :
    TautologicalFiber p ≃ₗ[ℂ] ℂ where
  toFun := fiberCoordinate i p
  invFun c := ⟨c • patchVector i (lineChart i p), by
    rw [tautologicalLine_on_chart i p hp]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
  left_inv v := by
    apply Subtype.ext
    have hv := (tautologicalLine_on_chart i p hp).le v.property
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
    change fiberCoordinate i p v • patchVector i (lineChart i p)=v.val
    conv_rhs => rw [← hc]
    congr 1
    cases i
    · simpa [fiberCoordinate,patchVector] using congrArg Prod.snd hc.symm
    · simpa [fiberCoordinate,patchVector] using congrArg Prod.fst hc.symm
  right_inv c := by cases i <;> simp [fiberCoordinate,patchVector]
  map_add' v w := by cases i <;> rfl
  map_smul' c v := by cases i <;> rfl

def fiberEquiv (i : Bool) (p : PLine) (hp : p∈(lineChart i).source) :
    TautologicalFiber p ≃L[ℂ] ℂ := (fiberLinearEquiv i p hp).toContinuousLinearEquiv

@[simp] theorem fiberEquiv_apply (i : Bool) (p : PLine) (hp : p∈(lineChart i).source)
    (v : TautologicalFiber p) : fiberEquiv i p hp v=fiberCoordinate i p v := rfl

@[simp] theorem fiberEquiv_symm_apply (i : Bool) (p : PLine) (hp : p∈(lineChart i).source)
    (c : ℂ) : ((fiberEquiv i p hp).symm c).val=c • patchVector i (lineChart i p) := rfl

theorem tautological_finrank (p : PLine) : Module.finrank ℂ (TautologicalFiber p)=1 := by
  obtain ⟨i,hi⟩ := exists_lineChart p
  exact (fiberLinearEquiv i p hi).finrank_eq.trans (Module.finrank_self ℂ)

end WP.Geometry.ProjectiveLineBundle
