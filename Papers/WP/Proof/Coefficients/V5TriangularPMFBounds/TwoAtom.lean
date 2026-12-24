import Papers.WP.Proof.Statements.V5.CoefficientsWindows.PMFPrimitiveDefinitions
import Papers.WP.Proof.HigherOrder.V5RetainedMassFourier

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularPMF
open Set Filter WP.Task2.CoefficientsWindows
open scoped Topology

lemma atom_hasSum_one (p : PMF ℕ) : HasSum (atomMass p) 1 := by
  have hh := ENNReal.hasSum_toReal p.tsum_coe_ne_top
  rw [←ENNReal.tsum_toReal_eq p.apply_ne_top,p.tsum_coe,ENNReal.toReal_one] at hh
  exact hh

lemma atom_nonneg (p : PMF ℕ) (j : ℕ) : 0≤atomMass p j := ENNReal.toReal_nonneg

lemma atom_pair_le_one (p : PMF ℕ) : atomMass p 0+atomMass p 1≤1 := by
  have hh := (atom_hasSum_one p).summable.sum_le_tsum ({0,1}:Finset ℕ) (fun _ _ => atom_nonneg p _)
  simpa only [Finset.sum_pair (by omega : (0:ℕ)≠1),(atom_hasSum_one p).tsum_eq] using hh

lemma first_moment_summable (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) :
    Summable (fun j : ℕ => atomMass p j*(j:ℝ)) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (atom_nonneg p j) (Nat.cast_nonneg j)) _
    (hsecond.add (atom_hasSum_one p).summable)
  intro j
  have hh : (j:ℝ)≤(j:ℝ)^2+1 := by nlinarith only [sq_nonneg ((j:ℝ)-1/2)]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hh (atom_nonneg p j)

lemma centered_second_summable (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) (μ : ℝ) :
    Summable (fun j : ℕ => atomMass p j*((j:ℝ)-μ)^2) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (atom_nonneg p j) (sq_nonneg _)) _
    ((hsecond.mul_left 2).add ((atom_hasSum_one p).summable.mul_left (2*μ^2)))
  intro j
  have hh : ((j:ℝ)-μ)^2≤2*(j:ℝ)^2+2*μ^2 := by nlinarith only [sq_nonneg ((j:ℝ)+μ)]
  have hm := mul_le_mul_of_nonneg_left hh (atom_nonneg p j)
  nlinarith only [hm]

lemma two_atom_centered_lower (a b μ : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b≤1) :
    a*b≤a*μ^2+b*(1-μ)^2 := by
  have hS : 0≤a*μ^2+b*(1-μ)^2 := add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))
  have he : (a+b)*(a*μ^2+b*(1-μ)^2)-a*b=((a+b)*μ-b)^2 := by ring
  have hh : a*b≤(a+b)*(a*μ^2+b*(1-μ)^2) := by nlinarith only [sq_nonneg ((a+b)*μ-b),he]
  exact hh.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hab hS)

theorem variance_two_atom_lower_proof (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) :
    atomMass p 0*atomMass p 1≤lawVariance p := by
  have hs := centered_second_summable p hsecond (lawMean p)
  have hh := hs.sum_le_tsum ({0,1}:Finset ℕ)
    (fun j _ => mul_nonneg (atom_nonneg p j) (sq_nonneg ((j:ℝ)-lawMean p)))
  simp only [Finset.sum_pair (by omega : (0:ℕ)≠1),Nat.cast_zero,Nat.cast_one,zero_sub,neg_sq] at hh
  exact (two_atom_centered_lower _ _ _ (atom_nonneg p 0) (atom_nonneg p 1) (atom_pair_le_one p)).trans hh

theorem two_atom_fourier_contraction_proof (p : PMF ℕ) (θ : ℝ) :
    ‖lawCharacteristic p θ‖^2≤1-2*atomMass p 0*atomMass p 1*(1-Real.cos θ) := by
  have hh := HigherOrder.V5.retained_mass_fourier_proved (atomMass p) (atom_nonneg p) (atom_hasSum_one p) θ
  have he : lawCharacteristic p θ=∑' j : ℕ,(atomMass p j:ℂ)*Complex.exp ((((j:ℝ)*θ:ℝ):ℂ)*Complex.I) := by
    apply tsum_congr
    intro j
    congr 2
    push_cast
    ring
  rw [he]
  exact hh

end WP.V5.CoefficientsVolume.TriangularPMF
