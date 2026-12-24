import Papers.WP.Proof.Spectral.Huang.RecordSource.AdditiveTailBounds
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalOrbitalAssembly
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.AllE
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualSupplierTargets

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.NormalBorderedRetained
open WP.External Real Finset
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.RetainedProof

/-- Assemble the original all-order additive-domain expansion from the same
actual B/W/D and canonical inverse-genus coefficients. The raw positive tail
bounds are evaluated at the stated genus throughout. -/
theorem actual_source_additive_expansion_proved {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered) :
    ActualSupplierTargets.actual_source_expansion_target G H A Bsrc Wsrc Dsrc := by
  obtain ⟨C, hC, hraw⟩ := actual_canonical_orbital_allE G H A Bsrc Wsrc Dsrc
  obtain ⟨Kc, hKc, hcarrier⟩ := additive_complementary_boundary_tail G
  obtain ⟨Ks, hKs, hseparating⟩ := additive_ordered_separating_tail G
  let K := max Kc Ks
  let L := 4 * max C K
  let M := max 16777216 L
  have hK : 13 ≤ K := hKc.trans (le_max_left _ _)
  have hCK : C ≤ L := by dsimp [L]; omega
  have hLM : L ≤ M := le_max_right _ _
  have hMN : 16777216 ≤ M := le_max_left _ _
  have hC_M : C ≤ M := hCK.trans hLM
  have hM : 8 ≤ M := hC.trans hC_M
  refine ⟨M, hM, ?_⟩
  intro g n R f T B hg htest hdom
  let ρ := huangOrder R T
  let s := (n + 1 : ℝ)
  let V : ℝ := ((M * ρ : ℕ) : ℝ) ^ M
  let D : ℝ := s ^ (R + 2) / (g : ℝ) ^ (R + 1)
  let E : ℝ := ((K * ρ : ℕ) : ℝ) ^ (K * ρ) / (g : ℝ) ^ (R + 1) * s ^ (R + 2)
  have hρ : 1 ≤ ρ := huang_order_pos R T
  have hs : 1 ≤ s := by dsimp [s]; have hn := Nat.cast_nonneg (α := ℝ) n; linarith
  have hs0 : 0 ≤ s := by linarith
  have hBase : (1 : ℝ) ≤ ((M * ρ : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ M * ρ by nlinarith)
  have hMreal : (16777216 : ℝ) ≤ M := by exact_mod_cast hMN
  have hPower : 16777216 * (ρ : ℝ) ^ 2 ≤ V := by
    have hm₂ : (16777216 : ℝ) ≤ (M : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M)
        (show 0 ≤ (M : ℝ) - 1 by linarith)]
    have hpow := pow_le_pow_right₀ hBase (show 2 ≤ M by omega)
    calc
      _ ≤ (M : ℝ) ^ 2 * (ρ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hm₂ (sq_nonneg _)
      _ = ((M * ρ : ℕ) : ℝ) ^ 2 := by push_cast; ring
      _ ≤ _ := hpow
  have hAdd : 16777216 * s * (s + (ρ : ℝ) ^ 2) ≤ g := by
    calc
      _ = 16777216 * s ^ 2 + (16777216 * (ρ : ℝ) ^ 2) * s := by ring
      _ ≤ (M : ℝ) * s ^ 2 + V * s := add_le_add
        (mul_le_mul_of_nonneg_right hMreal (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hPower hs0)
      _ ≤ _ := hdom
  have hSmall : ((C * ρ : ℕ) : ℝ) ^ C * s ≤ g := by
    have hm := constant_power_mono C M ρ (by omega) hρ hC_M
    have hv : V * s ≤ g := (le_add_of_nonneg_left (by positivity : 0 ≤ (M : ℝ) * s ^ 2)).trans hdom
    exact (mul_le_mul_of_nonneg_right hm hs0).trans hv
  have hFour : 4 * (ρ : ℝ) ≤ g := by
    have hρr : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
    have h1 : (ρ : ℝ) ≤ (ρ : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ρ) (sub_nonneg.mpr hρr)]
    calc
      _ ≤ 16777216 * (ρ : ℝ) ^ 2 := by linarith [sq_nonneg (ρ : ℝ)]
      _ ≤ 16777216 * (s + (ρ : ℝ) ^ 2) := by linarith
      _ ≤ 16777216 * s * (s + (ρ : ℝ) ^ 2) := by
        have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ 16777216 * (s + (ρ : ℝ) ^ 2) by positivity)
        nlinarith
      _ ≤ _ := hAdd
  have hR : R + 1 ≤ ρ := by dsimp [ρ, huangOrder]; omega
  have hRec : 2 * R < ambientFactorialIndex g n := by
    have hRr : (R : ℝ) + 1 ≤ ρ := by exact_mod_cast hR
    have hsmall : (2 : ℝ) * R < g := by linarith
    have hNat : 2 * R < g := by exact_mod_cast hsmall
    exact hNat.trans_le (by unfold ambientFactorialIndex; omega)
  have hTρ : T ≤ ρ := (Nat.le_ceil T).trans (by
    exact_mod_cast (show ⌈T⌉₊ ≤ ρ by dsimp [ρ, huangOrder]; omega))
  have hwhole : T < Real.pi * ((g : ℝ) - 1 + (n : ℝ) / 2) := by
    have hG : (3 : ℝ) ≤ g := by exact_mod_cast hg
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hh := mul_le_mul_of_nonneg_right Real.two_le_pi
      (show 0 ≤ (g : ℝ) - 1 + (n : ℝ) / 2 by linarith)
    linarith
  have hBound (t : ℕ) (ht : t ≤ ρ) :
      16777216 * s * (s + (t : ℝ) ^ 2) ≤ g := by
    have ht' : (t : ℝ) ≤ ρ := by exact_mod_cast ht
    exact (show 16777216 * s * (s + (t : ℝ) ^ 2) ≤ 16777216 * s * (s + (ρ : ℝ) ^ 2) by
      gcongr).trans hAdd
  have hc : ∀ h a k : ℕ, 1 ≤ k → WP.Stable h (a + k) →
      carrierComplexity h a k ≤ ⌊2 * T / Real.pi⌋₊ →
      ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
        complementaryBoundaryTail G g n h a k R x ≤
          E * (1 + ∑ i, x i) ^ (2 * ρ) * exp (∑ i, x i) := by
    intro h a k hk hst hcomp x hx
    obtain ⟨htρ, hkρ⟩ := huang_carrier_support_order R h a k T htest.1 hk hst hcomp
    let t := carrierOrder h a k R
    have ht : 1 ≤ t := by dsimp [t, carrierOrder]; omega
    have hst' : 3 ≤ 2 * h + a + k := by unfold WP.Stable at hst; omega
    have hh := hcarrier g n h a k R hg hk hst' (hBound t htρ) x hx
    have hconst : ((Kc * t : ℕ) : ℝ) ^ (Kc * t) ≤ ((K * ρ : ℕ) : ℝ) ^ (K * ρ) :=
      (full_cost_power_mono Kc K t (by omega) ht (le_max_left _ _)).trans
        (graded_order_mono (by omega) ht htρ)
    have hΛ : 0 ≤ ∑ i, x i := sum_nonneg (fun i _ => hx i)
    apply hh.trans
    dsimp [E, s]
    gcongr
    linarith
  have hsep : ∀ x : ℝ, 0 ≤ x → orderedSeparatingTail G g n (R + 1) x ≤ E * exp x := by
    intro x hx
    have hconst : ((Ks * (R + 1) : ℕ) : ℝ) ^ (Ks * (R + 1)) ≤
        ((K * ρ : ℕ) : ℝ) ^ (K * ρ) :=
      (full_cost_power_mono Ks K (R + 1) (by omega) (by omega) (le_max_right _ _)).trans
        (graded_order_mono (by omega) (by omega) hR)
    apply (hseparating g n (R + 1) hg (by omega) (hBound (R + 1) hR) x hx).trans
    dsimp [E, s]
    gcongr
  have hout := hraw g n R f T B E hg htest hSmall hRec hwhole (by dsimp [E, s]; positivity) hc hsep
  have hcompress := (orbital_prefactor_compression C K ρ hC hK hρ).trans
    (full_cost_power_mono L M ρ (by omega) hρ hLM)
  calc
    _ ≤ _ := hout
    _ = D * ((((K * ρ : ℕ) : ℝ) ^ (K * ρ) + ((C * ρ : ℕ) : ℝ) ^ (C * ρ)) *
        ((C * ρ : ℕ) : ℝ) ^ (C * ρ)) * exp (3 * T) * B := by dsimp [D, E, s]; ring
    _ ≤ D * (((M * ρ : ℕ) : ℝ) ^ (M * ρ)) * exp (3 * T) * B := by
      have hB : 0 ≤ B := htest.2.1
      have hD : 0 ≤ D := by dsimp [D, s]; positivity
      gcongr
    _ = _ := by dsimp [D, s]; ring

end WP.V5.Spectral.NormalBorderedRetained
