import Papers.WP.Proof.Critical.CutCriticalCuts
import Papers.WP.Proof.V5.ShortCurves.Definitions

/-! Literal positive-series envelope before replacing the unstable functions
by their small-argument bounds. All cusp counts, including zero, are allowed. -/
noncomputable section
namespace WP.V5.Stage1.CriticalGraph
open WP.Critical WP.V5.Task2.ShortCurves Finset

lemma coefficient_mass_le_shifted_tsum (f : PowerSeries ℝ) (p N : ℕ)
    (hf : ∀ m, 0 ≤ PowerSeries.coeff m f ∧ PowerSeries.coeff m f ≤ 1)
    (hzero : ∀ m, m < p → PowerSeries.coeff m f = 0)
    (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    cutCoefficientMass N f z ≤ ∑' q : ℕ, PowerSeries.coeff (q+p) f*z^(q+p) := by
  have hs : Summable (fun m : ℕ => PowerSeries.coeff m f*z^m) :=
    (summable_geometric_of_lt_one hz hz1).of_nonneg_of_le
      (fun m => mul_nonneg (hf m).1 (pow_nonneg hz m))
      (fun m => by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hf m).2 (pow_nonneg hz m))
  have he := hs.sum_add_tsum_nat_add p
  have hsum : (∑ m ∈ range p, PowerSeries.coeff m f*z^m) = 0 := by
    apply sum_eq_zero
    intro m hm
    rw [hzero m (mem_range.mp hm),zero_mul]
  rw [hsum,zero_add] at he
  rw [he]
  exact hs.sum_le_tsum _ (fun m _ => mul_nonneg (hf m).1 (pow_nonneg hz m))

lemma disk_mass_le_source (N : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    cutCoefficientMass N cutPhi01 z ≤ unstableDiskCuspSeries z := by
  have hb := coefficient_mass_le_shifted_tsum cutPhi01 2 N cutPhi01_coeff_bounds
    (fun m hm => by simp [cutPhi01,show ¬2 ≤ m by omega]) z hz hz1
  convert hb using 1
  unfold unstableDiskCuspSeries
  apply tsum_congr
  intro q
  simp only [cutPhi01,PowerSeries.coeff_mk,show 2 ≤ q+2 by omega,ite_true,
    Nat.cast_add,Nat.cast_ofNat]
  ring

lemma annulus_mass_le_source (N : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    cutCoefficientMass N cutPhi02 z ≤ unstableAnnulusCuspSeries z := by
  have hb := coefficient_mass_le_shifted_tsum cutPhi02 1 N cutPhi02_coeff_bounds
    (fun m hm => by simp [cutPhi02,show ¬1 ≤ m by omega]) z hz hz1
  convert hb using 1
  unfold unstableAnnulusCuspSeries
  apply tsum_congr
  intro q
  simp only [cutPhi02,PowerSeries.coeff_mk,show 1 ≤ q+1 by omega,ite_true,
    Nat.cast_add,Nat.cast_one]
  ring

lemma allocation_mass_le_source (u v N : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    cutCoefficientMass N (cutCuspAllocationSeries u v) z ≤
      unstableDiskCuspSeries z^u*unstableAnnulusCuspSeries z^v := by
  have h01 : ∀m,0 ≤ PowerSeries.coeff m cutPhi01 := fun m => (cutPhi01_coeff_bounds m).1
  have h02 : ∀m,0 ≤ PowerSeries.coeff m cutPhi02 := fun m => (cutPhi02_coeff_bounds m).1
  have h01m := cutCoefficientMass_nonneg N cutPhi01 z h01 hz
  have h02m := cutCoefficientMass_nonneg N cutPhi02 z h02 hz
  refine (cutCoefficientMass_mul_le N _ _ z
    (cutSeries_pow_nonneg _ h01 u) (cutSeries_pow_nonneg _ h02 v) hz).trans ?_
  exact mul_le_mul
    ((cutCoefficientMass_pow_le N _ z h01 hz u).trans
      (pow_le_pow_left₀ h01m (disk_mass_le_source N z hz hz1) u))
    ((cutCoefficientMass_pow_le N _ z h02 hz v).trans
      (pow_le_pow_left₀ h02m (annulus_mass_le_source N z hz hz1) v))
    (cutCoefficientMass_nonneg N _ z (cutSeries_pow_nonneg _ h02 v) hz)
    (pow_nonneg (h01m.trans (disk_mass_le_source N z hz hz1)) u)

lemma allocation_coeff_source_envelope (u v w : ℕ) (hw : 1 ≤ w) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, ∀ h n N : ℕ, H₀ ≤ h →
      (n : ℝ) ≤ A*Real.sqrt h → N+w+n = h+u →
      ((n.factorial : ℝ)/Real.Gamma h)*PowerSeries.coeff n
        (cutCuspAllocationSeries u v*cutStableAllocationSeries w N) ≤
      C*(h : ℝ)^((u : ℝ)-w+1)*
        unstableDiskCuspSeries (n/h)^u*unstableAnnulusCuspSeries (n/h)^v := by
  obtain ⟨C₁,hC₁,H₁,hweighted⟩ := cutGammaWeightedSum_bound u A hA
  obtain ⟨C₂,hC₂,H₂,hratio⟩ := cutStableGammaRatio_bound u w hw A hA
  obtain ⟨H₃,hH₃⟩ := exists_nat_ge (1+4*A^2)
  refine ⟨(3 : ℝ)^w*(C₂*C₁),by positivity,max H₁ (max H₂ H₃),?_⟩
  intro h n N hh hn hdegree
  have hH : (H₃ : ℝ) ≤ h := by exact_mod_cast (show H₃ ≤ h by omega)
  have hp : 0 < (h : ℝ) := by nlinarith [sq_nonneg A]
  have hsq : (n : ℝ)^2 ≤ A^2*(h : ℝ) := by
    have he := (sq_le_sq₀ (Nat.cast_nonneg n) (by positivity : 0 ≤ A*Real.sqrt h)).mpr hn
    simpa only [mul_pow,Real.sq_sqrt hp.le] using he
  have hhalf : 2*(n : ℝ) ≤ h := by nlinarith [sq_nonneg ((h : ℝ)-2*n)]
  have hz : 0 ≤ (n : ℝ)/h := by positivity
  have hz1 : (n : ℝ)/h < 1 := by apply (div_lt_iff₀ hp).mpr; linarith
  have hnonneg := cutGammaWeightedSum_nonneg (cutCuspAllocationSeries u v) u n h
    (cutCuspAllocation_coeff_nonneg u v) hp hhalf
  have hwbound := (hweighted h n (by omega) hn _ (cutCuspAllocation_coeff_nonneg u v)).trans
    (mul_le_mul_of_nonneg_left (allocation_mass_le_source u v n _ hz hz1) (by positivity))
  have hb := mul_le_mul (hratio h n (by omega) hn) hwbound hnonneg
    (by positivity : 0 ≤ C₂*(h : ℝ)^(1-(w : ℝ)))
  have hcoeff := cutAllocation_coeff_upper (cutCuspAllocationSeries u v) u w N n h hw
    (by exact_mod_cast (show 0 < (h : ℝ) from hp)) hdegree
    (cutCuspAllocation_coeff_nonneg u v) hhalf
  refine hcoeff.trans (mul_le_mul_of_nonneg_left hb (by positivity) |>.trans_eq ?_)
  rw [show (u : ℝ)-(w : ℝ)+1 = 1-(w : ℝ)+(u : ℝ) by ring,
    Real.rpow_add hp,Real.rpow_natCast]
  ring

end WP.V5.Stage1.CriticalGraph
