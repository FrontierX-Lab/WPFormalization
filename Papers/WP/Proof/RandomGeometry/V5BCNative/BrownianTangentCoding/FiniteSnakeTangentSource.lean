import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeLabelLifetimes
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CoupledGaussianSource

/-! Use the original finite-snake kernel in the Gaussian label coupling
over Curien–Le Gall's endpoint windows, as used in v5's measured tangent argument. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WP.V5.Brownian.TangentCoding

/-- Given a finite lifetime distribution, the joint lifetime–label law
on the actual finite-space contour paths. -/
def finiteSnakeLifetimeLabelLaw {T : ℝ} (hT : 0 ≤ T) (ν : ProbabilityMeasure C(ℝ, ℝ)) :
    ProbabilityMeasure (C(ℝ, ℝ) × C(ℝ, ℝ)) :=
  ⟨ν.toMeasure ⊗ₘ finiteSnakeLabelKernelOnPaths hT, inferInstance⟩

/-- The finite Gaussian label input for the tangent coupling is supplied
by the actual path kernel. Nonnegativity and Hölder regularity are checked
on the same finite lifetime paths occurring in the matched windows. -/
theorem couple_finiteSnake_labels_of_lifetime_event
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq Ω]
    {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (P : Measure Ω) [IsProbabilityMeasure P] (e X : Ω → C(ℝ, ℝ))
    (heM : Measurable e) (hXM : Measurable X)
    (η : Kernel Ω C(ℝ, ℝ)) [IsMarkovKernel η]
    (F : Set Ω) (hF : MeasurableSet F)
    (hLifetime : ∀ ω ∈ F, (∀ t ∈ Icc 0 T, 0 ≤ e ω t) ∧ (∀ t, 0 ≤ X ω t) ∧ X ω 0 = 0 ∧
      (∀ t ∈ finiteEndWindows T a b, e ω t = X ω (tangentTime T a t)) ∧
      sInf (e ω '' Icc a b) = sInf (X ω '' (Iic (b-T) ∪ Ici a)))
    (hHolder : ∀ ω ∈ F, ∃ K : ℝ≥0, HolderOnWith K (1 / 8) (e ω) (Icc 0 T))
    (hPlane : ∀ ω ∈ F,
      IsGaussianProcess (fun (t : ℝ) (z : C(ℝ, ℝ)) => z t) (η ω) ∧
      (∀ t : ℝ, (∫ z, z t ∂ η ω) = 0) ∧
      ∀ s t : ℝ, cov[fun z => z s, fun z => z t; η ω] = planeLifetimeCovariance (X ω) s t) :
    let κ := (finiteSnakeLabelKernelOnPaths (ha.trans (hab.le.trans hb))).comap e heM
    ∃ Q : Measure ((Ω × C(ℝ, ℝ)) × (Ω × C(ℝ, ℝ))), IsProbabilityMeasure Q ∧
      Q.map (fun q => (e q.1.1, q.1.2)) = (P ⊗ₘ κ).map (fun q => (e q.1, q.2)) ∧
      Q.map (fun q => (X q.2.1, q.2.2)) = (P ⊗ₘ η).map (fun q => (X q.1, q.2)) ∧
      (∀ᵐ q ∂ Q, q.1.1 = q.2.1) ∧
      Q {q | q.1.1 = q.2.1 ∧ q.1.1 ∈ F ∧
        ∀ t ∈ finiteEndWindows T a b, q.1.2 t = q.2.2 (tangentTime T a t)} = P F := by
  dsimp only
  refine couple_gaussian_labels_of_lifetime_event ha hab hb P e X heM hXM _ η F hF hLifetime ?_ hPlane
  intro ω hω
  exact finiteSnakeLabelKernelOnPaths_moments (ha.trans (hab.le.trans hb)) (e ω)
    (hLifetime ω hω).1 (hHolder ω hω)

end WP.V5.Brownian.TangentCoding
