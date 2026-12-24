import Papers.WP.Proof.External.Classical.ActualOneCurveTwistsFromCartierSquares
import Papers.WP.Proof.External.Classical.ActualOnePointNefFromIntegralPencilCuts

/-!
# One-point nefness from one-curve surface bounds

Only positive integral pencils and interior exponents require surface
data. A zero first rank requires no twisted sheaves. Both boundary
classes belong to the resulting closed real cone.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.NefFoundations

variable {K : Type} [Field K] {T : Scheme.{0}} {p : T ⟶ Spec (CommRingCat.of K)}
open WP.External WP.AlgebraicGeometry

/-- One common nonzero scale for the three actual finite cycles. -/
def OneCurveCycleCut (K : Type) [Field K] (M : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ (T : Scheme.{0}) (q : T ⟶ Spec (CommRingCat.of K)) (_ : IsProper q)
    (X Y Z : SurfacePointCut q) (s : ℝ),
    s ≠ 0 ∧
    (actualProperCycleDegree q X.cycle : ℝ) = s * M (k - 1) ∧
    (actualProperCycleDegree q Y.cycle : ℝ) = s * M k ∧
    (actualProperCycleDegree q Z.cycle : ℝ) = s * M (k + 1) ∧
    (0 < X.rank → Nonempty (OneCurveTwists X Y Z))

/-- The empty first cycle causes no division by zero. Only the square
of the common scale is cancelled. -/
theorem OneCurveCycleCut.teissier {M : ℕ → ℝ} {k : ℕ} (h : OneCurveCycleCut K M k) :
    M (k - 1) * M (k + 1) ≤ M k ^ 2 := by
  obtain ⟨T, q, hq, X, Y, Z, s, hs, h₁, h₂, h₃, hE⟩ := h
  rw [X.degree_eq, Int.cast_natCast] at h₁
  rw [Y.degree_eq, Int.cast_natCast] at h₂
  rw [Z.degree_eq, Int.cast_natCast] at h₃
  have hi : (X.rank : ℝ) * Z.rank ≤ (Y.rank : ℝ) ^ 2 := by
    by_cases hx : X.rank = 0
    · simpa only [hx, Nat.cast_zero, zero_mul] using sq_nonneg (Y.rank : ℝ)
    obtain ⟨E⟩ := hE (Nat.pos_of_ne_zero hx)
    exact E.index
  rw [h₁, h₂, h₃, mul_mul_mul_comm, ← sq, mul_pow s (M k) 2] at hi
  exact le_of_mul_le_mul_left hi (sq_pos_of_ne_zero hs)

variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- Surface witnesses only for strictly positive integral coefficients. -/
def OneCurvePencil (K : Type) [Field K] (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Prop :=
  ∀ i j u v k : ℕ, 1 ≤ k → k < d →
    let a := ((i : ℝ) + 1) • x + ((j : ℝ) + 1) • y
    let b := ((u : ℝ) + 1) • x + ((v : ℝ) + 1) • y
    OneCurveCycleCut K (fun t => I (a ^ (d - t) * b ^ t)) k

/-- For dimension zero or one there is no interior index. -/
theorem oneCurvePencil_small (K : Type) [Field K] (I : A →ₗ[ℝ] ℝ) (x y : A)
    {d : ℕ} (hd : d ≤ 1) : OneCurvePencil K I x y d := by
  intro _ _ _ _ k hk hkd
  exact (not_lt_of_ge (hd.trans hk) hkd).elim

theorem OneCurvePencil.teissier {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ}
    (h : OneCurvePencil K I x y d) (a b : A)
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
theorem actualOnePointNefViaOneCurve {P : PsiTheory}
    (I : IntersectionRealization.{0} P) (g : ℕ)
    (cuts : OneCurvePencil K (I.classes g 1).integral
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
