import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Orbital
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalMonomialBounds
import Papers.WP.Proof.Spectral.Huang.Detector.HuangPolynomialData

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.NormalSourceMean
open WP.External Real Filter Finset Polynomial MeasureTheory
open scoped _root_.Topology

theorem critical_actual_monomial_error {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : WP.V5.Local.WPSource.ClassicalWPSource Bsrc)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource Wsrc A.bordered) (b : HuangBump) (M L B : ℝ)
    (hM : 0 < M) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (htest : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j : ℝ) * L) B) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ D : ℕ, 2 ≤ D ∧
      ∀ᶠ g : ℕ in atTop, ∀ n q j : ℕ, 2 ≤ q → 1 ≤ j → j < q →
        (n + 1 : ℝ) ≤ M * sqrt g → (L + 2) * q ≤ (g : ℝ) ^ θ →
        huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n (q - 2)
          (huangConvolutionTest b j) ((j : ℝ) * L) ≤
          ((D * q : ℕ) : ℝ) ^ (D * q) / (g : ℝ) ^ (q - 1) * (n + 1 : ℝ) ^ q := by
  obtain ⟨θ, hθ, C, hC, hevent⟩ := critical_actual_orbital_remainder G H A Bsrc Wsrc Dsrc M hM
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


theorem critical_actual_base_orbital_bound {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : WP.V5.Local.WPSource.ClassicalWPSource Bsrc)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource Wsrc A.bordered) (b : HuangBump)
    (d : HuangPolynomialData G H A b) (M : ℝ) (hM : 0 < M) :
    ∀ᶠ g : ℕ in atTop, ∀ n : ℕ, (n + 1 : ℝ) ≤ M * sqrt g →
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n 0
        (huangConvolutionTest b 1) d.length ≤ (g : ℝ) := by
  obtain ⟨θ, hθ, D, _hD, hmono⟩ := critical_actual_monomial_error G H A Bsrc Wsrc Dsrc b M d.length d.bound
    hM d.length_ge_one d.bound_nonneg d.convolution_tests
  have hs := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
    ((tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop ((d.length + 2) * 2)))
  have hl := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
    (eventually_ge_atTop (M ^ 2 * (((D * 2 : ℕ) : ℝ) ^ (D * 2))))
  filter_upwards [hmono, hs, hl, eventually_ge_atTop 1] with g hmg hsg hlg hg
  intro n hn
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hsq : (n + 1 : ℝ) ^ 2 ≤ M ^ 2 * g := by
    have hh : (n + 1 : ℝ) ^ 2 ≤ (M * sqrt g) ^ 2 := by gcongr
    nlinarith [sq_sqrt hg0.le]
  have hscale : (n + 1 : ℝ) ^ 2 / (g : ℝ) ≤ M ^ 2 := (div_le_iff₀ hg0).mpr hsq
  have hm := hmg n 2 1 (by norm_num) (by norm_num) (by norm_num) hn hsg
  simp only [Nat.reduceSub, Nat.cast_one, one_mul, pow_one] at hm
  calc
    _ ≤ _ := hm
    _ = (((D * 2 : ℕ) : ℝ) ^ (D * 2)) * ((n + 1 : ℝ) ^ 2 / (g : ℝ)) := by ring
    _ ≤ (((D * 2 : ℕ) : ℝ) ^ (D * 2)) * M ^ 2 :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ ≤ (g : ℝ) := by nlinarith

end WP.V5.Spectral.NormalSourceMean
