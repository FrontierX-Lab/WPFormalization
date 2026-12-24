import Papers.WP.Proof.Geometry.ComplexVectorBundleReal
import Papers.WP.Proof.Geometry.HyperplaneSections
import Papers.WP.Proof.Geometry.ConformalCurvaturePairing

/-! The actual ambient coordinate forms supply global smooth sections which
are unit frames on the two original O(1) charts. -/
noncomputable section
open scoped ContDiff Manifold Topology
namespace WP.Geometry.LineConnection
open ProjectiveNodal ProjectiveLineBundle FubiniStudy Bundle

instance hyperplaneRealVectorBundle : VectorBundle ℝ hyperplaneModel HyperplaneFiber :=
  complexVectorBundle_real

instance hyperplaneRealSmoothBundle :
    ContMDiffVectorBundle ∞ hyperplaneModel HyperplaneFiber projectiveRealModel :=
  complexSmoothVectorBundle_real

/-- The exact original analytic ambient section is smooth over the reals. -/
theorem ambientFormSection_real_smooth (A : (ℂ × ℂ) →L[ℂ] ℂ) :
    ContMDiff projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel)) ∞
      (ambientFormSectionTotal A) := by
  intro p
  have h := (ambientFormSection_analytic A).of_le (show (∞ : ℕ∞ω) ≤ ω by simp) p
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

def frameAmbient (i : Bool) : (ℂ × ℂ) →L[ℂ] ℂ :=
  if i then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ

def globalFrame (i : Bool) (p : PLine) : HyperplaneFiber p :=
  ambientFormSection (frameAmbient i) p

theorem globalFrame_smooth (i : Bool) :
    ContMDiff projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel)) ∞
      (fun p => (⟨p, globalFrame i p⟩ : HyperplaneTotal)) :=
  ambientFormSection_real_smooth (frameAmbient i)

theorem globalFrame_coordinate (i : Bool) (p : PLine) (hp : p ∈ (lineChart i).source) :
    hyperplaneFiberEquiv i p hp (globalFrame i p) = 1 := by
  rw [globalFrame, ambientFormSection_coordinate]
  cases i <;> rfl

theorem globalFrame_ne_zero (i : Bool) (p : PLine) (hp : p ∈ (lineChart i).source) :
    globalFrame i p ≠ 0 := by
  intro h
  have hh := globalFrame_coordinate i p hp
  rw [h, map_zero] at hh
  exact zero_ne_one hh

theorem globalFrame_decomposition (i : Bool) (p : PLine) (hp : p ∈ (lineChart i).source)
    (u : HyperplaneFiber p) :
    u = hyperplaneFiberEquiv i p hp u • globalFrame i p := by
  apply (hyperplaneFiberEquiv i p hp).injective
  rw [(hyperplaneFiberEquiv i p hp).map_smul, globalFrame_coordinate, smul_eq_mul, mul_one]

theorem globalFrame_complex_smul_smooth (c : ℂ) (i : Bool) :
    ContMDiff projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel)) ∞
      (fun p => (⟨p, c • globalFrame i p⟩ : HyperplaneTotal)) := by
  have h := ambientFormSection_real_smooth (c • frameAmbient i)
  exact h

end WP.Geometry.LineConnection
