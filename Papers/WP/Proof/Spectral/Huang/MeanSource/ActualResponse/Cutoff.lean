import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtensionObjects
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ActualResponse
open Set Real CriticalMeanProof

/-- An actual compact C-infinity cutoff, with a full plateau extending
past a. It does not force tests to vanish at the source endpoint a. -/
theorem exists_exceptional_cutoff (a r0 r1:ℝ) (h0:1<r0) (h01:r0<r1) (h1a:r1<a) :
    ∃ χ:ℝ→ℝ,ExceptionalTest χ ∧ (∀x,0≤χ x ∧ χ x≤1) ∧
      (∀x,x≤r0 → χ x=0) ∧ (∀x∈Icc r1 (a+1),χ x=1) := by
  let c:ℝ := (a+1+r1)/2
  let f:ContDiffBump c :=
    ⟨(a+1-r1)/2,c-r0,by linarith,by dsimp [c];linarith⟩
  refine ⟨f,⟨f.contDiff,f.hasCompactSupport,?_⟩,fun x=>⟨f.nonneg,f.le_one⟩,?_,?_⟩
  · intro x hx
    rw [f.tsupport_eq] at hx
    have hd := Metric.mem_closedBall.mp hx
    rw [Real.dist_eq] at hd
    have hh := (abs_le.mp hd).1
    change 1<x
    dsimp [f,c] at hh
    linarith
  · intro x hx
    apply f.zero_of_le_dist
    rw [Real.dist_eq]
    have hh := neg_le_abs (x-c)
    change c-r0≤|x-c|
    linarith
  · intro x hx
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    dsimp [f,c]
    constructor <;> linarith [hx.1,hx.2]

end WP.V5.Spectral.ActualResponse
