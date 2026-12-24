import Papers.WP.Proof.External.Classical.ActualOnePointNefAtFiniteCuts
import Papers.WP.Proof.AlgebraicGeometry.ActualProjSaturatedCartierFlag

/-! Cartier flags retaining the two actual inverse line modules used at each stage. -/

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

/-- Pairing of ambient classes with closed subschemes. Its value on the
unit over a finite subscheme counts the scheme rank, with multiplicity. -/
structure CartierPairing (A : Type) [CommRing A] [Algebra ℝ A]
    (q : W ⟶ Spec (CommRingCat.of K)) where
  integral : ∀ {Y : Scheme.{0}}, (Y ⟶ W) → A →ₗ[ℝ] ℝ
  unit : ∀ {Y : Scheme.{0}} (t : Y ⟶ W) [IsClosedImmersion t] [IsFinite (t ≫ q)],
    integral t 1 = ((t ≫ q).finrank default : ℝ)

/-- The single divisor restriction formula for an inverse line and its
class. This formula is tested on the actual ideal of the immersion. -/
def CartierPairing.represents (J : CartierPairing A q) (L : W.Modules) (x : A) : Prop :=
  ∀ {T U : Scheme.{0}} (t : T ⟶ W) (i : U ⟶ T) [IsClosedImmersion t] [IsClosedImmersion i],
    CartierEquations i → Nonempty ((Scheme.Modules.pullback t).obj L ≅ ideal i) →
    ∀ z : A, J.integral (i ≫ t) z = J.integral t (x * z)

/-- The two counts record how often each inverse line was used. -/
inductive TwoLineFlag (L M : W.Modules) :
    ℕ → ℕ → {T : Scheme.{0}} → (T ⟶ W) → Prop
  | nil : TwoLineFlag L M 0 0 (𝟙 W)
  | left {m n : ℕ} {T U : Scheme.{0}} (t : T ⟶ W) (i : U ⟶ T) :
      TwoLineFlag L M m n t → IsClosedImmersion i → CartierEquations i →
      Nonempty ((Scheme.Modules.pullback t).obj L ≅ ideal i) →
      TwoLineFlag L M (m + 1) n (i ≫ t)
  | right {m n : ℕ} {T U : Scheme.{0}} (t : T ⟶ W) (i : U ⟶ T) :
      TwoLineFlag L M m n t → IsClosedImmersion i → CartierEquations i →
      Nonempty ((Scheme.Modules.pullback t).obj M ≅ ideal i) →
      TwoLineFlag L M m (n + 1) (i ≫ t)

private theorem flag_append {m : ℕ} {T : Scheme.{0}} {t : T ⟶ W}
    (h : ActualSchemeCartierFlag m t) {U : Scheme.{0}} (i : U ⟶ T)
    (hi : IsClosedImmersion i) (he : CartierEquations i) :
    ActualSchemeCartierFlag (m + 1) (i ≫ t) := by
  induction h with
  | nil => simpa using ActualSchemeCartierFlag.cons i (𝟙 U) hi he (.nil U)
  | cons j k hj ej _ ih =>
    rw [← Category.assoc]
    exact .cons j _ hj ej (ih i hi he)

variable {L M : W.Modules} {m n : ℕ} {T : Scheme.{0}} {t : T ⟶ W}

theorem TwoLineFlag.flag (h : TwoLineFlag L M m n t) :
    ActualSchemeCartierFlag (m + n) t := by
  induction h with
  | nil => exact .nil _
  | left t i _ hi he _ ih => rw [Nat.succ_add]; exact flag_append ih i hi he
  | right t i _ hi he _ ih => exact flag_append ih i hi he

/-- Repeated restriction gives the entire mixed monomial, irrespective
of the order or the chosen representatives of the two families. -/
theorem TwoLineFlag.integral {J : CartierPairing A q} {x y : A}
    (h : TwoLineFlag L M m n t) (hx : J.represents L x) (hy : J.represents M y) (z : A) :
    J.integral t z = J.integral (𝟙 W) (x ^ m * y ^ n * z) := by
  induction h generalizing z with
  | nil => simp only [pow_zero, one_mul]
  | left t i h hi he d ih =>
    let _ := h.flag.isClosedImmersion
    rw [hx t i he d, ih]
    congr 1
    ring
  | right t i h hi he d ih =>
    let _ := h.flag.isClosedImmersion
    rw [hy t i he d, ih]
    congr 1
    ring

end WP.NefFoundations
