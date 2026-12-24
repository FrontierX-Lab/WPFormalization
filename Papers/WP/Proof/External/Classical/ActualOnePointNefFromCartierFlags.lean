import Papers.WP.Proof.External.Classical.ActualPencilInverseLineClasses

/-! The original one-point target from one ambient pairing and two inverse lines. -/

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

open WP.External

/-- Entirely geometric data. Powers may be chosen separately for each
slice. The two members of that slice use the same tensor exponent. -/
def PencilFlagAt (q : W ⟶ Spec (CommRingCat.of K)) (L M : W.Modules)
    (i j u v d k : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ MixedCartierFlagSlice q
    (pencilInverseLine L M i j n) (pencilInverseLine L M u v n) (d - (k + 1)) (k - 1)

variable {J : CartierPairing A q} {L M : W.Modules} {I : A →ₗ[ℝ] ℝ} {r : ℝ}

/-- This statement also covers one-parameter tests against the second
boundary class by choosing the pair of coefficient vectors (i,1),(0,1). -/
theorem PencilFlagAt.scaled [IsProper q] {i j u v d k : ℕ}
    (h : PencilFlagAt q L M i j u v d k)
    (C : InverseLineClasses J) (hL : HasUnitFrames L) (hM : HasUnitFrames M)
    {x y : A} (hl : C.classOf L = x) (hm : C.classOf M = y)
    (hr : J.integral (𝟙 W) = r • I) (hr' : r ≠ 0) (hk : 1 ≤ k) (hd : k < d) :
    let a := (i : ℝ) • x + (j : ℝ) • y
    let b := (u : ℝ) • x + (v : ℝ) • y
    ScaledInterpolatingCartierSlice K (fun l => I (a ^ (d - l) * b ^ l)) k := by
  obtain ⟨n, hn, flag⟩ := h
  exact flag.scaled (C.pencil hL hM hl hm i j n) (C.pencil hL hM hl hm u v n)
    hr (Nat.cast_ne_zero.mpr hn.ne') hr' hk hd

/-- No identities comparing three separate cycle degrees with the mixed
pairings occur in the hypotheses. They follow from divisor restriction. -/
theorem actualOnePointNefFromCartierFlags [IsProper q] {P : PsiTheory}
    (R : IntersectionRealization.{0} P) (g : ℕ)
    (B : CartierPairing (R.classes g 1).Carrier q) (C : InverseLineClasses B)
    (hL : HasUnitFrames L) (hM : HasUnitFrames M)
    (hl : C.classOf L = (R.classes g 1).psi 0) (hm : C.classOf M = (R.classes g 1).kappa₁)
    (hr : B.integral (𝟙 W) = r • (R.classes g 1).integral) (hr' : r ≠ 0)
    (cuts : ∀ i j u v k : ℕ, 1 ≤ k → k < dimension g 1 →
      PencilFlagAt q L M (i + 1) (j + 1) (u + 1) (v + 1) (dimension g 1) k) :
    Nonempty (OnePointNefRealization.{0} P g) := by
  apply actualOnePointNefAtFiniteCuts (K := K) R g
  intro i j u v k hk hd
  simpa only [Nat.cast_add, Nat.cast_one] using
    (cuts i j u v k hk hd).scaled C hL hM hl hm hr hr' hk hd

end WP.NefFoundations
