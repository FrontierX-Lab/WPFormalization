import Papers.WP.Proof.External.Classical.ActualInterpolatingCartierSlice

/-! A finite scheme evaluation test on each positive integral pencil. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.NefFoundations

variable {K : Type} [Field K]
open WP.External WP.AlgebraicGeometry

variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- Surface witnesses only for strictly positive integral coefficients. -/
def InterpolatingPencil (K : Type) [Field K] (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Prop :=
  ∀ i j u v k : ℕ, 1 ≤ k → k < d →
    let a := ((i : ℝ) + 1) • x + ((j : ℝ) + 1) • y
    let b := ((u : ℝ) + 1) • x + ((v : ℝ) + 1) • y
    ScaledInterpolatingCartierSlice K (fun t => I (a ^ (d - t) * b ^ t)) k

theorem InterpolatingPencil.teissier {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ}
    (h : InterpolatingPencil K I x y d) (a b : A)
    (ha : twoClassCone x y a) (hb : twoClassCone x y b) (k : ℕ) (hk : 1 ≤ k) (hd : k < d) :
    I (a ^ (d - (k - 1)) * b ^ (k - 1)) * I (a ^ (d - (k + 1)) * b ^ (k + 1)) ≤
      I (a ^ (d - k) * b ^ k) ^ 2 := by
  let D : ℝ × ℝ →ₗ[ℝ] A :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight x + (LinearMap.snd ℝ ℝ ℝ).smulRight y
  have mem (z : A) (hz : twoClassCone x y z) :
      z ∈ D '' closure (positiveDivisorRays positiveIntegralPairs) := by
    obtain ⟨s, t, hs, ht, rfl⟩ := hz
    rw [closure_positiveIntegralPairs]
    exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  refine mixedDegree_on_closed_rays D I positiveIntegralPairs d k hk hd ?_ (mem a ha) (mem b hb)
  rintro _ ⟨i, j, rfl⟩ _ ⟨u, v, rfl⟩
  exact (h i j u v k hk hd).teissier

/-- The original one-point target, conditional on the same realized class
algebra and positive integral pencil cuts. -/
theorem actualOnePointNefAtFiniteCuts {P : PsiTheory}
    (I : IntersectionRealization.{0} P) (g : ℕ)
    (cuts : InterpolatingPencil K (I.classes g 1).integral
      ((I.classes g 1).psi 0) (I.classes g 1).kappa₁ (dimension g 1)) :
    Nonempty (OnePointNefRealization.{0} P g) := by
  let B := I.classes g 1
  let C : NefIntersectionCalculus B :=
    { Nef := twoClassCone (B.psi 0) B.kappa₁
      teissier := cuts.teissier }
  refine ⟨⟨I, C, ?_, ?_⟩⟩
  · exact ⟨1, 0, zero_le_one, le_rfl, by simp [B]⟩
  · exact ⟨0, 1, le_rfl, zero_le_one, by simp [B]⟩

end WP.NefFoundations
