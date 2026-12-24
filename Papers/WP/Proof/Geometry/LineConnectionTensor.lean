import Papers.WP.Proof.Geometry.LineGlobalFrames

/-! Differences of actual complex-compatible connections on the same O(1)
are scalar-valued intrinsic one-forms, independently of the chosen frame. -/
noncomputable section
open scoped ContDiff Manifold Topology
namespace WP.Geometry.LineConnection
open ProjectiveNodal ProjectiveLineBundle FubiniStudy Bundle

abbrev Connection := CovariantDerivative projectiveRealModel hyperplaneModel HyperplaneFiber

/-- The ordinary complex-connection condition, in addition to Mathlib's real
Leibniz rule: constant complex scalars commute on differentiable sections. -/
def ComplexCompatible (D : Connection) : Prop :=
  ∀ (c : ℂ) (s : ∀ p, HyperplaneFiber p) (p : PLine),
    MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p → D (c • s) p = c • D s p

def endomorphismDifference (D E : Connection) (p : PLine) :
    HyperplaneFiber p →L[ℝ] TangentSpace projectiveRealModel p →L[ℝ] HyperplaneFiber p :=
  D.difference E p

theorem endomorphismDifference_section (D E : Connection)
    (s : ∀ p, HyperplaneFiber p) (p : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) :
    endomorphismDifference D E p (s p) = D s p - E s p := by
  exact IsCovariantDerivativeOn.difference_apply D.isCovariantDerivativeOnUniv
    E.isCovariantDerivativeOnUniv (Set.mem_univ p) hs

theorem endomorphismDifference_complex_smul (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E) (p : PLine)
    (c : ℂ) (u : HyperplaneFiber p) :
    endomorphismDifference D E p (c • u) = c • endomorphismDifference D E p u := by
  let i := preferredChart p
  let a := hyperplaneFiberEquiv i p (preferredChart_mem p) u
  let s : ∀ q, HyperplaneFiber q := a • globalFrame i
  have hs := (globalFrame_complex_smul_smooth a i).mdifferentiableAt (by simp) (x := p)
  have hcs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,(c • s) q⟩ : HyperplaneTotal)) p := by
    have h := (globalFrame_complex_smul_smooth (c * a) i).mdifferentiableAt (by simp) (x := p)
    convert h using 1
    funext q
    simp [s, mul_smul]
  have hv : s p = u := (globalFrame_decomposition i p (preferredChart_mem p) u).symm
  rw [← hv, ← Pi.smul_apply, endomorphismDifference_section D E (c • s) p hcs,
    endomorphismDifference_section D E s p hs, hD c s p hs, hE c s p hs]
  apply ContinuousLinearMap.ext
  intro v
  change c • D s p v - c • E s p v = c • (D s p v - E s p v)
  exact (smul_sub c (D s p v) (E s p v)).symm

def differenceInFrame (D E : Connection) (i : Bool) (p : PLine)
    (hp : p ∈ (lineChart i).source) : TangentSpace projectiveRealModel p →L[ℝ] ℂ :=
  (realHyperplaneFiberEquiv i p hp).toContinuousLinearMap.comp
    (endomorphismDifference D E p (globalFrame i p))

theorem differenceInFrame_action (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    (i : Bool) (p : PLine) (hp : p ∈ (lineChart i).source)
    (u : HyperplaneFiber p) (v : TangentSpace projectiveRealModel p) :
    endomorphismDifference D E p u v = differenceInFrame D E i p hp v • u := by
  have hframe := globalFrame_decomposition i p hp
    (endomorphismDifference D E p (globalFrame i p) v)
  change endomorphismDifference D E p (globalFrame i p) v =
    differenceInFrame D E i p hp v • globalFrame i p at hframe
  conv_lhs => rw [globalFrame_decomposition i p hp u]
  rw [endomorphismDifference_complex_smul D E hD hE]
  change hyperplaneFiberEquiv i p hp u •
    endomorphismDifference D E p (globalFrame i p) v = _
  rw [hframe, smul_comm, ← globalFrame_decomposition i p hp u]

theorem differenceInFrame_independent (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    (i j : Bool) (p : PLine) (hi : p ∈ (lineChart i).source) (hj : p ∈ (lineChart j).source) :
    differenceInFrame D E i p hi = differenceInFrame D E j p hj := by
  apply ContinuousLinearMap.ext
  intro v
  have h := (differenceInFrame_action D E hD hE i p hi (globalFrame i p) v).symm.trans
    (differenceInFrame_action D E hD hE j p hj (globalFrame i p) v)
  have hh := congrArg (hyperplaneFiberEquiv i p hi) h
  simpa only [(hyperplaneFiberEquiv i p hi).map_smul, globalFrame_coordinate,
    smul_eq_mul, mul_one] using hh

def scalarDifference (D E : Connection) (p : PLine) :
    TangentSpace projectiveRealModel p →L[ℝ] ℂ :=
  differenceInFrame D E (preferredChart p) p (preferredChart_mem p)

theorem scalarDifference_eq_frame (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    (i : Bool) (p : PLine) (hp : p ∈ (lineChart i).source) :
    scalarDifference D E p = differenceInFrame D E i p hp :=
  differenceInFrame_independent D E hD hE _ i p (preferredChart_mem p) hp

theorem scalarDifference_action (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    (p : PLine) (u : HyperplaneFiber p) (v : TangentSpace projectiveRealModel p) :
    endomorphismDifference D E p u v = scalarDifference D E p v • u :=
  differenceInFrame_action D E hD hE _ p (preferredChart_mem p) u v

theorem scalarDifference_section (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    (s : ∀ p, HyperplaneFiber p) (p : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) (v : TangentSpace projectiveRealModel p) :
    D s p v - E s p v = scalarDifference D E p v • s p := by
  rw [← scalarDifference_action D E hD hE,
    endomorphismDifference_section D E s p hs]
  rfl

theorem scalarDifference_unique (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    (α : ∀ p, TangentSpace projectiveRealModel p →L[ℝ] ℂ)
    (hα : ∀ (p : PLine) (u : HyperplaneFiber p) (v : TangentSpace projectiveRealModel p),
      endomorphismDifference D E p u v = α p v • u) :
    α = scalarDifference D E := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  let i := preferredChart p
  have hp := preferredChart_mem p
  have h := (hα p (globalFrame i p) v).symm.trans
    (scalarDifference_action D E hD hE p (globalFrame i p) v)
  have hh := congrArg (hyperplaneFiberEquiv i p hp) h
  simpa only [(hyperplaneFiberEquiv i p hp).map_smul, globalFrame_coordinate,
    smul_eq_mul, mul_one] using hh

theorem fubiniStudy_complexCompatible : ComplexCompatible hyperplaneCovariantDerivative :=
  hyperplaneCovariantDerivative_complex_smul

theorem conformal_complexCompatible (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) :
    ComplexCompatible (ConformalChern.conformalCovariantDerivative φ hφ) :=
  ConformalChern.conformalCovariantDerivative_complex_smul φ hφ

end WP.Geometry.LineConnection
