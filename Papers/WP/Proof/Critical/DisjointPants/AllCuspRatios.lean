import Papers.WP.Proof.Critical.DisjointPants.Integration
import Papers.WP.Proof.Critical.SurvivingMixedVolumePrefactor

/-! Fixed cusp removal, retaining bounded and zero cusp sequences. The existing
positive-critical argument needed n→∞; this argument needs only enough actual
cusp slots for the requested removal. -/
noncomputable section
set_option maxHeartbeats 0
namespace WP.V5.Critical.DisjointPants
open WP WP.RandomGeometry WP.Critical Filter
open scoped Topology

lemma profile_shift (r : ℕ) (n : ℕ → ℕ) (hn : ∀ᶠ g in atTop, r ≤ n g) :
    Tendsto (fun g => profileC (((n g-r:ℕ):ℝ)/g)/profileC ((n g:ℝ)/g))
      atTop (𝓝 1) := by
  induction r with
  | zero =>
    convert tendsto_const_nhds (x := (1:ℝ)) using 1
    funext g
    simp only [Nat.sub_zero]
    exact div_self (Analysis.volume_profile_C_pos _ (by positivity)).ne'
  | succ r ih =>
    have ha := pants_adjacent_profile_tendsto_one (fun g => n g-r) (by
      filter_upwards [hn] with g hg
      omega)
    have ht := ha.mul (ih (hn.mono (fun _ h => by omega)))
    simp only [one_mul] at ht
    apply ht.congr'
    filter_upwards [] with g
    rw [show n g-r-1=n g-(r+1) by omega]
    exact div_mul_div_cancel₀ (Analysis.volume_profile_C_pos _ (by positivity)).ne'

lemma inverse_cusp_step (P : PsiTheory) (r : ℕ) (n : ℕ → ℕ)
    (hn : ∀ᶠ g in atTop, r+1 ≤ n g) :
    Tendsto (fun g => (2*g*profileC ((n g:ℝ)/g))*
      volumeModel P g (n g-(r+1))/volumeModel P g (n g-r)) atTop (𝓝 1) := by
  have hc := pants_cusp_ratio_tendsto_one P (fun g => n g-(r+1))
  have hp := profile_shift (r+1) n hn
  have ht := (hc.mul hp).inv₀ (by norm_num : (1:ℝ)*1 ≠ 0)
  simp only [one_mul,inv_one] at ht
  apply ht.congr'
  filter_upwards [hn,eventually_ge_atTop (2:ℕ)] with g hng hg
  rw [show n g-(r+1)+1=n g-r by omega]
  have hg0 : (g:ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hC : profileC ((n g:ℝ)/g) ≠ 0 :=
    (Analysis.volume_profile_C_pos _ (by positivity)).ne'
  have hC' : profileC (((n g-(r+1):ℕ):ℝ)/g) ≠ 0 :=
    (Analysis.volume_profile_C_pos _ (by positivity)).ne'
  have hv : volumeModel P g (n g-r) ≠ 0 := (volume_pos P g _ hg).ne'
  have hv' : volumeModel P g (n g-(r+1)) ≠ 0 := (volume_pos P g _ hg).ne'
  field_simp

lemma cusp_removal_normalized (P : PsiTheory) (r : ℕ) (n : ℕ → ℕ)
    (hn : ∀ᶠ g in atTop, r ≤ n g) :
    Tendsto (fun g => (2*g*profileC ((n g:ℝ)/g))^r*
      volumeModel P g (n g-r)/volumeModel P g (n g)) atTop (𝓝 1) := by
  induction r with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    simp [volume_pos P g (n g) hg |>.ne']
  | succ r ih =>
    have ht := (inverse_cusp_step P r n hn).mul (ih (hn.mono (fun _ h => by omega)))
    simp only [one_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hv : volumeModel P g (n g-r) ≠ 0 := (volume_pos P g _ hg).ne'
    rw [pow_succ]
    field_simp

lemma critical_label_scale_zero (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 0))
    (r : ℕ) (hr : 0 < r) :
    Tendsto (fun g : ℕ => ((n g).descFactorial (2*r):ℝ)/(g:ℝ)^r) atTop (𝓝 0) := by
  have ht := hn.pow (2*r)
  rw [zero_pow (by omega : 2*r ≠ 0)] at ht
  apply squeeze_zero' (Eventually.of_forall (fun g => by positivity)) _ ht
  filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
  have hs : (Real.sqrt (g:ℝ))^(2*r)=(g:ℝ)^r := by
    rw [pow_mul,Real.sq_sqrt (by positivity)]
  rw [div_pow,hs]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow (n g) (2*r))
    (by positivity)

/-- The original ordered cusp-label scale, including c=0 and r=0. No
assumption n→∞ or eventual positive number of cusps is needed. -/
lemma critical_label_scale (n : ℕ → ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c)) (r : ℕ) :
    Tendsto (fun g : ℕ => ((n g).descFactorial (2*r):ℝ)/(g:ℝ)^r)
      atTop (𝓝 (c^(2*r))) := by
  by_cases hr : r=0
  · subst r
    simp
  by_cases hc0 : c=0
  · subst c
    simpa [zero_pow (by omega : 2*r ≠ 0)] using critical_label_scale_zero n hn r (by omega)
  · exact surviving_critical_label_scale n c (lt_of_le_of_ne hc (Ne.symm hc0)) hn r

/-- The pure-pants root volume has its exact (8π²g)^(-r) scale also along
bounded-cusp and zero-density sequences, whenever its r removed slots exist. -/
lemma cusp_removal_critical (P : PsiTheory) (r : ℕ) (n : ℕ → ℕ)
    (hd : Tendsto (fun g : ℕ => (n g:ℝ)/g) atTop (𝓝 0))
    (hn : ∀ᶠ g in atTop, r ≤ n g) :
    Tendsto (fun g => (8*Real.pi^2*g)^r *
      volumeModel P g (n g-r)/volumeModel P g (n g)) atTop (𝓝 1) := by
  have hC := surviving_profile_C_zero _ (fun _ => by positivity) hd
  have hs := ((tendsto_const_nhds (x := (4*Real.pi^2:ℝ))).div hC
    (by positivity : (4*Real.pi^2:ℝ) ≠ 0)).pow r
  have hh := hs.mul (cusp_removal_normalized P r n hn)
  norm_num only [div_self (by positivity : (4*Real.pi^2:ℝ) ≠ 0),one_pow,one_mul,mul_one] at hh
  apply hh.congr'
  filter_upwards [] with g
  have hp := (Analysis.volume_profile_C_pos ((n g:ℝ)/g) (by positivity)).ne'
  change (4*Real.pi^2/profileC ((n g:ℝ)/g))^r *
    ((2*g*profileC ((n g:ℝ)/g))^r*volumeModel P g (n g-r)/volumeModel P g (n g)) = _
  rw [div_pow]
  field_simp
  simp only [mul_pow]
  rw [show (8:ℝ)^r=(4:ℝ)^r*2^r by rw [←mul_pow]; norm_num]
  ring

end WP.V5.Critical.DisjointPants
