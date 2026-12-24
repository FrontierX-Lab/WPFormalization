import Papers.WP.Proof.V5.ShortCurves.Proofs.CuspAllocation.StableSeries
import Papers.WP.Proof.V5.ShortCurves.Definitions

/-! Complete source I.1 on its literal convergent real series. The unstable
small-z statements and stable full generating identity are actual proofs. -/

noncomputable section
namespace WP.V5.Stage1.CuspAllocation
open Set Filter Asymptotics Task2.ShortCurves
open scoped Topology

lemma disk_series_remainder :
    (fun z : ℝ => unstableDiskCuspSeries z-z^2/2) =O[𝓝[>] (0 : ℝ)]
      (fun z : ℝ => z^3) := by
  let a : ℕ → ℝ := fun q => 1/(((q : ℝ)+2)*((q : ℝ)+1))
  have ha (q : ℕ) : 0 ≤ a q ∧ a q ≤ 1 := by
    dsimp [a]
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
  have he (z : ℝ) : unstableDiskCuspSeries z = ∑' q : ℕ, a q*z^(q+2) := by
    unfold unstableDiskCuspSeries
    apply tsum_congr
    intro q
    dsimp [a]
    ring
  have ha0 : a 0 = 1/2 := by dsimp [a]; norm_num
  have hf : (fun z : ℝ => unstableDiskCuspSeries z-z^2/2) =
      (fun z : ℝ => (∑' q : ℕ, a q*z^(q+2))-a 0*z^2) := by
    funext z
    rw [he z,ha0]
    ring
  rw [hf]
  exact weighted_power_remainder_isBigO a ha 2

lemma annulus_series_remainder :
    (fun z : ℝ => unstableAnnulusCuspSeries z-z) =O[𝓝[>] (0 : ℝ)]
      (fun z : ℝ => z^2) := by
  let a : ℕ → ℝ := fun q => 1/((q : ℝ)+1)
  have ha (q : ℕ) : 0 ≤ a q ∧ a q ≤ 1 := by
    dsimp [a]
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr
      have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      linarith
  have he (z : ℝ) : unstableAnnulusCuspSeries z = ∑' q : ℕ, a q*z^(q+1) := by
    unfold unstableAnnulusCuspSeries
    apply tsum_congr
    intro q
    dsimp [a]
    ring
  have ha0 : a 0 = 1 := by dsimp [a]; norm_num
  have hf : (fun z : ℝ => unstableAnnulusCuspSeries z-z) =
      (fun z : ℝ => (∑' q : ℕ, a q*z^(q+1))-a 0*z^1) := by
    funext z
    rw [he z,ha0,one_mul,pow_one]
  rw [hf]
  exact weighted_power_remainder_isBigO a ha 1

/-- Whole original I.1: both unstable errors and every positive stable h. -/
theorem cusp_allocation_series_proved :
    (fun z : ℝ => unstableDiskCuspSeries z-z^2/2) =O[𝓝[>] (0 : ℝ)]
      (fun z : ℝ => z^3) ∧
    (fun z : ℝ => unstableAnnulusCuspSeries z-z) =O[𝓝[>] (0 : ℝ)]
      (fun z : ℝ => z^2) ∧
    (∀ h : ℕ, 1 ≤ h → ∀ z ∈ Ico (0 : ℝ) 1,
      (∑' q : ℕ, Real.Gamma ((h : ℝ)+q)/(q.factorial : ℝ)*z^q) =
        Real.Gamma (h : ℝ)*(1-z)^(-(h : ℤ))) := by
  exact ⟨disk_series_remainder,annulus_series_remainder,stable_gamma_series⟩

end WP.V5.Stage1.CuspAllocation
