import Papers.WP.Proof.External.Classical.ActualPrimitiveTwistVanishing

/-! One Hilbert polynomial for the primitive twists yields every mixed
direction with its correct homogeneous scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

open Filter
variable {P F G H : W.Modules} {d : ℕ}

variable {I : A →ₗ[ℝ] ℝ} {x y z : A} {a : ℝ} {J : ℕ → A →ₗ[ℝ] ℝ}


/-- The expansion on the original two inverse lines. The high twist
direction z need not agree with the second inverse class. -/
def PrimitiveHilbert (q : W ⟶ Spec (CommRingCat.of K)) (P L M : W.Modules)
    (J : ℕ → A →ₗ[ℝ] ℝ) (z x y : A) (d : ℕ) : Prop :=
  ∀ b c : ℕ, ∀ᶠ n : ℕ in atTop, ranks q P L M n b c =
    ∑ i ∈ Finset.range (d + 1), J i ((n • z - b • x - c • y) ^ i)

theorem ray_identity (x y z : A) (m s b c : ℕ) :
    z - (s * b * m) • x - (s * b + s * c) • y =
      z - b • ((s : ℝ) • ((m : ℝ) • x + y)) - c • ((s : ℝ) • y) := by
  simp only [Nat.cast_smul_eq_nsmul, add_smul, smul_add, smul_smul]
  rw [show b * (s * m) = s * b * m by ring, mul_comm b s, mul_comm c s]
  abel

theorem PrimitiveHilbert.ray_leading (h : PrimitiveHilbert q P L M J z x y d)
    (ht : J d = a • I) (hl : HasUnitFrames L) (hm : HasUnitFrames M) (m s : ℕ) :
    LeadingHilbert q P (ray L M m s) (ray L M 0 s) I
      ((s : ℝ) • ((m : ℝ) • x + y)) ((s : ℝ) • y) d a := by
  have he := eventually_triangle (p := fun n b c =>
    ranks q P L M n (s * b * m) (s * b + s * c) =
      ∑ i ∈ Finset.range (d + 1), J i ((n • z - (s * b * m) • x - (s * b + s * c) • y) ^ i))
    (fun _ _ => h _ _) d
  filter_upwards [he] with n hn
  refine ⟨n • z, J, ht, fun b c hbc => ?_⟩
  rw [ray_ranks q P hl hm, hn b c hbc, ray_identity]

theorem PrimitiveHilbert.ray_difference (h : PrimitiveHilbert q P L M J z x y d)
    (ht : J d = a • I) (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (m s i : ℕ) (hi : i ≤ d) :
    ∀ᶠ n : ℕ in atTop, diff (ranks q P (ray L M m s) (ray L M 0 s) n) (d - i) i =
      (((d.factorial : ℝ) * a) * (s : ℝ) ^ d) * I (((m : ℝ) • x + y) ^ (d - i) * y ^ i) := by
  filter_upwards [(h.ray_leading ht hl hm m s).compare i hi] with n hn
  rw [hn, smul_pow, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
    Nat.sub_add_cancel hi, map_smul, smul_eq_mul, ← mul_assoc]

end Bivariate
end WP.NefFoundations
