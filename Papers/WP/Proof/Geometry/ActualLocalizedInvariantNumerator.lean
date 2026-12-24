import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! Invariant fractions have invariant numerators over an invariant principal open. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations

/-- A fixed localized element is represented by a fixed numerator over a power of the original
invariant element. The finite orbit supplies one exponent that clears all denominator relations. -/
theorem exists_invariant_numerator_of_fixed_localization {A B L G : Type}
    [CommRing A] [CommRing B] [CommRing L] [Algebra A B] [Algebra B L]
    [Group G] [Finite G] [MulSemiringAction G B] [MulSemiringAction G L]
    [SMulCommClass G A B] [Algebra.IsInvariant A B G] (d : A)
    [IsLocalization.Away (algebraMap A B d) L]
    (hAction : ∀ (g : G) (b : B), algebraMap B L (g • b) = g • algebraMap B L b)
    (y : L) (hY : ∀ g : G, g • y = y) :
    ∃ (n : ℕ) (a : A),
      y * algebraMap B L (algebraMap A B d) ^ n = algebraMap B L (algebraMap A B a) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let p := algebraMap A B d
  let f := algebraMap B L
  let actB (g : G) := MulSemiringAction.toRingHom G B g
  let actL (g : G) := MulSemiringAction.toRingHom G L g
  have hD (g : G) : actB g p = p := smul_algebraMap g d
  have hMapD (g : G) : actL g (f p) = f p :=
    (hAction g p).symm.trans (congrArg f (hD g))
  obtain ⟨m, b, hFraction⟩ := IsLocalization.Away.surj p y
  have hTranslation (g : G) : f (actB g b) = f b :=
    calc
      f (actB g b) = actL g (f b) := hAction g b
      _ = actL g (y * f p ^ m) := congrArg (actL g) hFraction.symm
      _ = y * f p ^ m := by
        rw [map_mul, map_pow, hMapD]
        exact congrArg (fun z : L => z * f p ^ m) (hY g)
      _ = f b := hFraction
  have hClears (g : G) : ∃ n : ℕ, p ^ n * actB g b = p ^ n * b := by
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      IsLocalization.exists_of_eq (M := Submonoid.powers p) (hTranslation g)
    exact ⟨n, hn⟩
  choose exponents hExponents using hClears
  let n := Finset.univ.sup exponents
  have hCommon (g : G) : p ^ n * actB g b = p ^ n * b := by
    have hle : exponents g ≤ n := Finset.le_sup (f := exponents) (Finset.mem_univ g)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hn : n = k + exponents g := hk.trans (Nat.add_comm _ _)
    rw [hn]
    simp only [pow_add, mul_assoc, hExponents g]
  have hFixed (g : G) : g • (p ^ n * b) = p ^ n * b := by
    change actB g (p ^ n * b) = p ^ n * b
    rw [map_mul, map_pow, hD]
    exact hCommon g
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (p ^ n * b) hFixed
  refine ⟨m + n, a, ?_⟩
  change y * f p ^ (m + n) = f (algebraMap A B a)
  rw [ha, map_mul, map_pow, ← hFraction, pow_add, ← mul_assoc, mul_comm (y * f p ^ m)]

/-- Localizing the fixed algebra at the original invariant denominator gives the fixed algebra
of the localized action. The algebra maps use the two given scalar towers. -/
theorem isInvariant_of_localizationAway {A B T L G : Type}
    [CommRing A] [CommRing B] [CommRing T] [CommRing L]
    [Algebra A B] [Algebra A T] [Algebra B L] [Algebra T L] [Algebra A L]
    [IsScalarTower A B L] [IsScalarTower A T L]
    [Group G] [Finite G] [MulSemiringAction G B] [MulSemiringAction G L]
    [SMulCommClass G A B] [Algebra.IsInvariant A B G] (d : A)
    [IsLocalization.Away d T] [IsLocalization.Away (algebraMap A B d) L]
    (hAction : ∀ (g : G) (b : B), algebraMap B L (g • b) = g • algebraMap B L b) :
    Algebra.IsInvariant T L G := by
  refine ⟨fun y hy => ?_⟩
  obtain ⟨n, a, ha⟩ := exists_invariant_numerator_of_fixed_localization d hAction y hy
  let invD : T := IsLocalization.Away.invSelf d
  let f := algebraMap T L
  let dL := algebraMap B L (algebraMap A B d)
  have hTower (a : A) : f (algebraMap A T a) = algebraMap B L (algebraMap A B a) :=
    (IsScalarTower.algebraMap_apply A T L a).symm.trans (IsScalarTower.algebraMap_apply A B L a)
  have hInverse : dL * f invD = 1 := by
    dsimp only [dL]
    rw [← hTower d, ← map_mul]
    exact (congrArg f (IsLocalization.Away.mul_invSelf (S := T) d)).trans (map_one f)
  refine ⟨algebraMap A T a * invD ^ n, ?_⟩
  calc
    f (algebraMap A T a * invD ^ n) = algebraMap B L (algebraMap A B a) * f invD ^ n := by
      rw [map_mul, map_pow, hTower]
    _ = (y * dL ^ n) * f invD ^ n := congrArg (fun z : L => z * f invD ^ n) ha.symm
    _ = y * (dL * f invD) ^ n := by rw [mul_assoc, mul_pow]
    _ = y := by rw [hInverse, one_pow, mul_one]

end WP.NefFoundations
