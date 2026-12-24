import Papers.WP.Proof.Spectral.Huang.Adapters.ProvedPolynomialTransfer
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalOrbitalAssembly

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral
open WP.External Real Filter
open scoped Topology

lemma convolution_support_order (L : ℝ) (_hL : 1 ≤ L) (q j : ℕ)
    (hq : 2 ≤ q) (hj : j < q) :
    huangOrder (q - 2) ((j : ℝ) * L) ≤ (⌈L⌉₊ + 1) * q := by
  have hceil : ⌈(j : ℝ) * L⌉₊ ≤ j * ⌈L⌉₊ := by
    apply Nat.ceil_le.mpr
    exact_mod_cast mul_le_mul_of_nonneg_left (Nat.le_ceil L) (Nat.cast_nonneg j)
  unfold huangOrder
  have hjm := Nat.mul_le_mul_right ⌈L⌉₊ hj.le
  have hqminus : q - 2 + 2 = q := by omega
  nlinarith

lemma monomial_prefactor_bound (C D q j ρ : ℕ) (L B : ℝ)
    (hq : 1 ≤ q) (hj : j ≤ q) (hρ : ρ ≤ (⌈L⌉₊ + 1) * q)
    (hD : C * (⌈L⌉₊ + 1) + 2 ≤ D)
    (hExp : exp (3 * L) ≤ D) (hB : B ≤ D) (hB0 : 0 ≤ B) :
    ((C * ρ : ℕ) : ℝ) ^ (C * ρ) * exp (3 * ((j : ℝ) * L)) * B ≤
      ((D * q : ℕ) : ℝ) ^ (D * q) := by
  let A : ℝ := (D * q : ℕ)
  have hA : 1 ≤ A := by dsimp [A]; exact_mod_cast (show 1 ≤ D * q by nlinarith)
  have hDq : (D : ℝ) ≤ A := by dsimp [A]; exact_mod_cast (show D ≤ D * q by nlinarith)
  have hCρ : C * ρ ≤ (C * (⌈L⌉₊ + 1)) * q := by nlinarith
  have hbase : ((C * ρ : ℕ) : ℝ) ≤ A := by
    dsimp [A]
    exact_mod_cast (show C * ρ ≤ D * q by nlinarith)
  have hfirst : ((C * ρ : ℕ) : ℝ) ^ (C * ρ) ≤ A ^ ((C * (⌈L⌉₊ + 1)) * q) := by
    calc
      _ ≤ A ^ (C * ρ) := by gcongr
      _ ≤ _ := pow_le_pow_right₀ hA hCρ
  have hsecond : exp (3 * ((j : ℝ) * L)) ≤ A ^ q := by
    rw [show 3 * ((j : ℝ) * L) = (j : ℝ) * (3 * L) by ring, exp_nat_mul]
    calc
      _ ≤ A ^ j := by gcongr; exact hExp.trans hDq
      _ ≤ _ := pow_le_pow_right₀ hA hj
  have hthird : B ≤ A ^ q := (hB.trans hDq).trans (le_self_pow₀ hA (by omega))
  calc
    _ ≤ A ^ ((C * (⌈L⌉₊ + 1)) * q) * A ^ q * A ^ q := by gcongr
    _ = A ^ ((C * (⌈L⌉₊ + 1) + 2) * q) := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_right₀ hA (Nat.mul_le_mul_right q hD)

def OrbitalEnvelope {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry.{u, v, w} G H) (M : ℝ) : Prop :=
    ∃ θ : ℝ, 0 < θ ∧ ∃ K : ℕ, 1 ≤ K ∧
      ∀ᶠ g : ℕ in atTop, ∀ (n R : ℕ) (f : ℝ → ℝ) (T B : ℝ),
        HuangTest f T B → (n + 1 : ℝ) ≤ M * sqrt g →
        (huangOrder R T : ℝ) ≤ (g : ℝ) ^ θ →
        huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n R f T ≤
          ((K * huangOrder R T : ℕ) : ℝ) ^ (K * huangOrder R T) /
            (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2) * exp (3 * T) * B

theorem monomial_error_of_orbital_envelope {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry.{u, v, w} G H) (b : HuangBump) (M L B : ℝ)
    (hR : OrbitalEnvelope G H A M) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (htest : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ D : ℕ, 2 ≤ D ∧
      ∀ᶠ g : ℕ in atTop, ∀ n q j : ℕ, 2 ≤ q → 1 ≤ j → j < q →
        (n + 1 : ℝ) ≤ M * sqrt g → (L + 2) * q ≤ (g : ℝ) ^ θ →
        huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n (q - 2)
          (huangConvolutionTest b j) ((j : ℝ) * L) ≤
          ((D * q : ℕ) : ℝ) ^ (D * q) / (g : ℝ) ^ (q - 1) * (n + 1 : ℝ) ^ q := by
  obtain ⟨θ, hθ, C, hC, hevent⟩ := hR
  obtain ⟨D, hD⟩ := exists_nat_gt
    (max ((C * (⌈L⌉₊ + 1) + 2 : ℕ) : ℝ) (max (exp (3 * L)) B))
  have hD0 : C * (⌈L⌉₊ + 1) + 2 ≤ D := by
    exact_mod_cast (le_max_left _ _).trans hD.le
  have hExp : exp (3 * L) ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hD.le)
  have hBD : B ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hD.le)
  refine ⟨θ, hθ, D, by omega, ?_⟩
  filter_upwards [hevent] with g hg
  intro n q j hq hj hjq hn hqg
  let ρ := huangOrder (q - 2) ((j : ℝ) * L)
  have hρq : ρ ≤ (⌈L⌉₊ + 1) * q := convolution_support_order L hL q j hq hjq
  have hρg : (ρ : ℝ) ≤ (g : ℝ) ^ θ := by
    apply (show (ρ : ℝ) ≤ ((⌈L⌉₊ + 1) * q : ℕ) by exact_mod_cast hρq).trans
    apply le_trans _ hqg
    push_cast
    have hh := (Nat.ceil_lt_add_one (by linarith : 0 ≤ L)).le
    nlinarith
  have hh := hg n (q - 2) (huangConvolutionTest b j) ((j : ℝ) * L) B (htest j hj) hn hρg
  have hp := monomial_prefactor_bound C D q j ρ L B (by omega) (by omega) hρq hD0 hExp hBD hB
  have hr1 : q - 2 + 1 = q - 1 := by omega
  have hr2 : q - 2 + 2 = q := by omega
  rw [hr1, hr2] at hh
  calc
    _ ≤ _ := hh
    _ = (((C * ρ : ℕ) : ℝ) ^ (C * ρ) * exp (3 * ((j : ℝ) * L)) * B) /
        (g : ℝ) ^ (q - 1) * (n + 1 : ℝ) ^ q := by ring
    _ ≤ _ := by gcongr

/-- v5 H's new monomial estimate for the literal convolution tests, before
normalizing by one more power of g. The classical test properties are ordinary
input hypotheses and will be instantiated from the concentrated multiplier theorem. -/
theorem critical_actual_monomial_error {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry.{u, v, w} G H) (b : HuangBump) (M L B : ℝ)
    (hM : 0 < M) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (htest : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ D : ℕ, 2 ≤ D ∧
      ∀ᶠ g : ℕ in atTop, ∀ n q j : ℕ, 2 ≤ q → 1 ≤ j → j < q →
        (n + 1 : ℝ) ≤ M * sqrt g → (L + 2) * q ≤ (g : ℝ) ^ θ →
        huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n (q - 2)
          (huangConvolutionTest b j) ((j : ℝ) * L) ≤
          ((D * q : ℕ) : ℝ) ^ (D * q) / (g : ℝ) ^ (q - 1) * (n + 1 : ℝ) ^ q := by
  exact monomial_error_of_orbital_envelope G H A b M L B
    (critical_actual_orbital_remainder G H A M hM) hL hB htest

end WP.V5.Spectral
