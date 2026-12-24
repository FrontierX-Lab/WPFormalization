import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.AllE
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalOrbitalAssembly

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.NormalSourceMean
open WP.External Real Filter Finset Polynomial MeasureTheory
open scoped _root_.Topology

/- The complete original OWN critical-domain assembly, consuming the direct
normal-B/W/D literal-limit identification. Only the approved normal intrinsic
input is used; the old broad-A input remains unlicensed and unused. -/
theorem critical_actual_orbital_remainder {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : WP.V5.Local.WPSource.ClassicalWPSource Bsrc)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource Wsrc A.bordered) (M : ℝ) (hM : 0 < M) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ K : ℕ, 1 ≤ K ∧
      ∀ᶠ g : ℕ in atTop, ∀ (n R : ℕ) (f : ℝ → ℝ) (T B : ℝ),
        HuangTest f T B → (n + 1 : ℝ) ≤ M * sqrt g →
        (huangOrder R T : ℝ) ≤ (g : ℝ) ^ θ →
        huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n R f T ≤
          ((K * huangOrder R T : ℕ) : ℝ) ^ (K * huangOrder R T) /
            (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2) * exp (3 * T) * B := by
  obtain ⟨C,hC,hraw⟩ := NormalBorderedRetained.actual_canonical_orbital_allE G H A Bsrc Wsrc Dsrc
  obtain ⟨θ₀, hθ₀, K, hK, htail⟩ := critical_tail_extension G M hM
  obtain ⟨θ, hθ, hθsmall⟩ := exists_between (show (0 : ℝ) <
    min θ₀ (min (1 / 4) (1 / (4 * ((C : ℝ) + 1)))) by positivity)
  have hθ₀' : θ < θ₀ := (lt_min_iff.mp hθsmall).1
  have hquarter : θ < 1 / 4 := (lt_min_iff.mp (lt_min_iff.mp hθsmall).2).1
  have hθC : θ * C < 1 / 2 := by
    have hh := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((C : ℝ) + 1))).mp
      (lt_min_iff.mp (lt_min_iff.mp hθsmall).2).2
    nlinarith
  let K' := 4 * max C K
  have hK' : 1 ≤ K' := by dsimp [K']; have hh := le_max_right C K; omega
  refine ⟨θ, hθ, K', hK', ?_⟩
  have hsub := (tendsto_natCast_atTop_atTop :
    Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop).eventually
    (critical_sublinear_order θ (by linarith))
  filter_upwards [htail, critical_record_genus_domain_nat M θ C hM hθC,
    critical_whole_carrier_exclusion θ (by linarith), hsub, eventually_ge_atTop 3]
    with g htailg hgen hwhole hsubg hg
  intro n R f T B htest hn hρg
  let ρ := huangOrder R T
  let D : ℝ := (n + 1 : ℝ) ^ (R + 2) / (g : ℝ) ^ (R + 1)
  let E : ℝ := ((K * ρ : ℕ) : ℝ) ^ (K * ρ) / (g : ℝ) ^ (R + 1) *
    (n + 1 : ℝ) ^ (R + 2)
  have hρ : 1 ≤ ρ := by dsimp [ρ, huangOrder]; omega
  have hT : 0 ≤ T := htest.1
  have hB : 0 ≤ B := htest.2.1
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have hρg₀ : (ρ : ℝ) ≤ (g : ℝ) ^ θ₀ := hρg.trans
    (rpow_le_rpow_of_exponent_le hg1 hθ₀'.le)
  have hrec : 2 * R < ambientFactorialIndex g n := by
    have hN : g ≤ ambientFactorialIndex g n := by unfold ambientFactorialIndex; omega
    have hRg : (R : ℝ) + 1 ≤ ρ := by exact_mod_cast (show R + 1 ≤ ρ by dsimp [ρ, huangOrder]; omega)
    have hρsmall := hsubg (ρ : ℝ) hρg
    have hh : (2 * R : ℝ) < g := by nlinarith
    have hh' : 2 * R < g := by exact_mod_cast hh
    exact hh'.trans_le hN
  have hcar : ∀ h a k : ℕ, 1 ≤ k → WP.Stable h (a + k) →
      carrierComplexity h a k ≤ ⌊2 * T / Real.pi⌋₊ →
      ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
        complementaryBoundaryTail G g n h a k R x ≤
          E * (1 + ∑ i, x i) ^ (2 * ρ) * exp (∑ i, x i) := by
    intro h a k hk hs hm x hx
    obtain ⟨htρ, hkρ⟩ := huang_carrier_support_order R h a k T hT hk hs hm
    have hstable : 3 ≤ 2 * h + a + k := by unfold WP.Stable at hs; omega
    have ht : 1 ≤ carrierOrder h a k R := by unfold carrierOrder; omega
    have htt : (carrierOrder h a k R : ℝ) ≤ (g : ℝ) ^ θ₀ :=
      (show (carrierOrder h a k R : ℝ) ≤ ρ by exact_mod_cast htρ).trans hρg₀
    have hh := htailg.1 n h a k R hk hstable hn htt x hx
    apply hh.trans
    have hΛ : 0 ≤ ∑ i, x i := sum_nonneg (fun i _ => hx i)
    have hcoef := graded_order_mono (by omega : 1 ≤ K) ht htρ
    dsimp [E]
    gcongr
    linarith
  have hsep : ∀ x : ℝ, 0 ≤ x → orderedSeparatingTail G g n (R + 1) x ≤ E * exp x := by
    intro x hx
    have hrρ : R + 1 ≤ ρ := by dsimp [ρ, huangOrder]; omega
    have hrr : ((R + 1 : ℕ) : ℝ) ≤ (g : ℝ) ^ θ₀ :=
      (show ((R + 1 : ℕ) : ℝ) ≤ ρ by exact_mod_cast hrρ).trans hρg₀
    have hh := htailg.2 n (R + 1) (by omega) hn hrr x hx
    apply hh.trans
    have hcoef := graded_order_mono (by omega : 1 ≤ K) (by omega : 1 ≤ R + 1) hrρ
    dsimp [E]
    gcongr
  have hTρ : T ≤ ρ := (Nat.le_ceil T).trans
    (show (⌈T⌉₊ : ℝ) ≤ ρ by exact_mod_cast (show ⌈T⌉₊ ≤ ρ by dsimp [ρ, huangOrder]; omega))
  have hrawout := hraw g n R f T B E hg htest (hgen n ρ hn hρg) hrec
    (hwhole n T (hTρ.trans hρg)) (by dsimp [E]; positivity) hcar hsep
  have hcompress := orbital_prefactor_compression C K ρ hC hK hρ
  calc
    _ ≤ _ := hrawout
    _ = D * ((((K * ρ : ℕ) : ℝ) ^ (K * ρ) + ((C * ρ : ℕ) : ℝ) ^ (C * ρ)) *
        ((C * ρ : ℕ) : ℝ) ^ (C * ρ)) * exp (3 * T) * B := by dsimp [D, E]; ring
    _ ≤ D * (((K' * ρ : ℕ) : ℝ) ^ (K' * ρ)) * exp (3 * T) * B := by
      gcongr
    _ = _ := by dsimp [D]; ring

end WP.V5.Spectral.NormalSourceMean
