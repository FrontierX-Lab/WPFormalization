import Papers.WP.Proof.Spectral.Huang.Sublinear.Threshold
import Papers.WP.Proof.Spectral.Huang.Sublinear.ActualCarrierTails
import Papers.WP.Proof.Spectral.Huang.Raw.SublinearSeparatingTail
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.AllE
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalOrbitalAssembly

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

universe u v w

namespace WP.V5.Spectral.NormalSourceMean
open WP WP.External Real Finset
open WP.V5.Spectral.RetainedProof

/-- The actual orbital expansion on the polynomial genus range of (S.15),
using the canonical coefficients from the normal bordered WP source. -/
theorem sublinear_actual_orbital_remainder {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : WP.V5.Local.WPSource.ClassicalWPSource Bsrc)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource Wsrc A.bordered) :
    ∃ C n₀ : ℕ, 1 ≤ C ∧ 2 ≤ n₀ ∧
      ∀ (g n R : ℕ) (f : ℝ → ℝ) (T B : ℝ),
        HuangTest f T B → n₀ ≤ n →
        ((C * huangOrder R T : ℕ) : ℝ) ^ C * (n + 1 : ℝ) ≤ g →
        huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n R f T ≤
          ((C * huangOrder R T : ℕ) : ℝ) ^ (C * huangOrder R T) /
            (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2) * exp (3 * T) * B := by
  obtain ⟨C, hC, hraw⟩ := NormalBorderedRetained.actual_canonical_orbital_allE G H A Bsrc Wsrc Dsrc
  obtain ⟨C₁, n₁, hC₁, hn₁, hcarrier⟩ := sublinear_complementary_carrier_tail
  obtain ⟨n₂, C₂, hn₂, hC₂, hseparate⟩ := SublinearSeparating.sublinear_ordered_separating_tail_bound
  let L := max 13 (max C₁ C₂)
  let K := 4 * max C L
  let n₀ := max n₁ n₂
  have hL : 13 ≤ L := le_max_left _ _
  have hC₁L : C₁ ≤ L := le_trans (le_max_left _ _) (le_max_right 13 _)
  have hC₂L : C₂ ≤ L := le_trans (le_max_right _ _) (le_max_right 13 _)
  have hCK : C ≤ K := (le_max_left C L).trans (by dsimp [K]; omega)
  have hLK : L ≤ K := (le_max_right C L).trans (by dsimp [K]; omega)
  have hK : 2 ≤ K := by omega
  refine ⟨K, n₀, by omega, hn₁.trans (le_max_left _ _), ?_⟩
  intro g n R f T B htest hn hdom
  let ρ := huangOrder R T
  let D : ℝ := (n + 1 : ℝ) ^ (R + 2) / (g : ℝ) ^ (R + 1)
  let E : ℝ := ((L * ρ : ℕ) : ℝ) ^ (L * ρ) * D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hρ : 1 ≤ ρ := huang_order_pos R T
  have hR : R + 1 ≤ ρ := huang_order_ge R T
  have hdomNat : (K * ρ) ^ K * (n + 1) ≤ g := by exact_mod_cast hdom
  have hbudget (J t : ℕ) (hJK : J ≤ K) (ht : t ≤ ρ) : J * (n + t ^ 2) ≤ g := calc
    _ ≤ J * (n + 1 + t ^ 2) := Nat.mul_le_mul_left J (by omega)
    _ ≤ (K * ρ) ^ K * (n + 1) :=
      sublinear_grade_genus_budget J K (n + 1) ρ t hK hJK (by omega) hρ ht
    _ ≤ _ := hdomNat
  have hgrade (J t : ℕ) (hJ : 1 ≤ J) (hJL : J ≤ L) (ht : 1 ≤ t) (htρ : t ≤ ρ) :
      ((J * t : ℕ) : ℝ) ^ (J * t) ≤ ((L * ρ : ℕ) : ℝ) ^ (L * ρ) :=
    (full_cost_power_mono J L t hJ ht hJL).trans (graded_order_mono (by omega) ht htρ)
  have hcar : ∀ h a k : ℕ, 1 ≤ k → Stable h (a + k) →
      carrierComplexity h a k ≤ ⌊2 * T / Real.pi⌋₊ →
      ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
        complementaryBoundaryTail G g n h a k R x ≤
          E * (1 + ∑ i, x i) ^ (2 * ρ) * exp (∑ i, x i) := by
    intro h a k hk hs hm x hx
    let m := carrierComplexity h a k
    let t := R + 1 + m
    have hm₁ : 1 ≤ m := by dsimp [m, carrierComplexity]; unfold Stable at hs; omega
    have ht : 1 ≤ t := by dsimp [t]; omega
    obtain ⟨hoρ, hkρ⟩ := huang_carrier_support_order R h a k T htest.1 hk hs hm
    have htρ : t ≤ ρ := by dsimp [t, m, carrierOrder, ρ] at *; omega
    have hh := (hcarrier P G g n h a k R hm₁ ((le_max_left _ _).trans hn)
      (hbudget C₁ t (hC₁L.trans hLK) htρ)).2 x hx
    have hΛ : 0 ≤ ∑ i, x i := sum_nonneg (fun i _ => hx i)
    have hcoef := hgrade C₁ t (by omega) hC₁L ht htρ
    refine hh.trans ?_
    change ((1 + ∑ i, x i) ^ k * exp (∑ i, x i)) *
      (((C₁ * t : ℕ) : ℝ) ^ (C₁ * t) * D) ≤ _
    calc
      _ = (((C₁ * t : ℕ) : ℝ) ^ (C₁ * t) * D) * (1 + ∑ i, x i) ^ k * exp (∑ i, x i) := by ring
      _ ≤ _ := by dsimp [E]; gcongr; linarith
  have hsep : ∀ x : ℝ, 0 ≤ x → orderedSeparatingTail G g n (R + 1) x ≤ E * exp x := by
    intro x hx
    have hgen : (C₂ : ℝ) * ((n + (R + 1) ^ 2 : ℕ) : ℝ) ≤ (g : ℝ) := by
      exact_mod_cast hbudget C₂ (R + 1) (hC₂L.trans hLK) hR
    have hh := hseparate P G g n (R + 1) (by omega) ((le_max_right _ _).trans hn) hgen x hx
    have hcoef := hgrade C₂ (R + 1) hC₂ hC₂L (by omega) hR
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hD) (by positivity))
  obtain ⟨hg, hrec, hwhole⟩ := sublinear_retained_domain K g n R T hK hdom
  have hrawout := hraw g n R f T B E hg htest
    (weaker_domain_mono C K R n g T (by omega) hCK hdom) hrec hwhole hE hcar hsep
  have hcompress := orbital_prefactor_compression C L ρ hC hL hρ
  have hB := htest.2.1
  calc
    _ ≤ _ := hrawout
    _ = D * ((((L * ρ : ℕ) : ℝ) ^ (L * ρ) + ((C * ρ : ℕ) : ℝ) ^ (C * ρ)) *
        ((C * ρ : ℕ) : ℝ) ^ (C * ρ)) * exp (3 * T) * B := by dsimp [ρ, D, E]; ring
    _ ≤ D * (((K * ρ : ℕ) : ℝ) ^ (K * ρ)) * exp (3 * T) * B := by gcongr
    _ = _ := by dsimp [ρ, D]; ring

end WP.V5.Spectral.NormalSourceMean
