import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixUniform.RemainingError
import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.MassTail

/-! Bounded source-only replay of already frozen actual tree proofs.
The canonical complete-side-tree source and normalizations are now genuinely
proved. Historical comments calling them ordinary inputs do not describe
the current mathematical closure; no such result is assumed here. -/


/-! Literal weak-prefix admissibility follows from the same strict ordinary
trajectory, with no new support Source field. -/
noncomputable section
open Set
namespace WP.V5.Brownian.BC.GrowingPrefixRN
open Common Common.Followup

def shiftSpine {θ : ℝ} (w : Spine θ) : Spine (continuationType (w.val 0)) := by
  refine ⟨fun n => w.val (n+1),?_⟩
  intro n
  have hs := w.property (n+1)
  convert hs using 1
  cases n <;> rfl

theorem valid_step_continuation {θ : ℝ} (w : Spine θ) :
    continuationType (w.val 0)∈Ico (0 : ℝ) Real.pi := by
  have hs := w.property 0
  exact ⟨hs.2.1.le,by linarith [hs.1,hs.2.2.2.1]⟩

theorem source_prefix_admissible : ∀ h : ℕ,∀ θ : SpineType,∀ w : Spine θ.val,
    PrefixAdmissible θ.val h (takePrefix h w.val) := by
  intro h
  induction h with
  | zero => intro θ w; exact θ.property
  | succ h ih =>
    intro θ w
    have hs := w.property 0
    refine ⟨θ.property.1,θ.property.2,hs.2.2.1,hs.2.2.2.1,?_,?_⟩
    · exact strictAdmissible_admissible _ _ _ hs.2.2.2.2
    · exact ih ⟨continuationType (w.val 0),valid_step_continuation w⟩ (shiftSpine w)

theorem prefix_admissible_terminal : ∀ h : ℕ,∀ θ : ℝ,∀ p : PrefixData h,
    PrefixAdmissible θ h p → prefixTerminal θ h p∈Ico (0 : ℝ) Real.pi := by
  intro h
  induction h with
  | zero => intro θ p hp; exact hp
  | succ h ih =>
    intro θ p hp
    exact ih _ _ hp.2.2.2.2.2

end WP.V5.Brownian.BC.GrowingPrefixRN


/-! Exact algebra of the original marked-prefix RN density. Its m/N marking
factor leaves the square-root size ratio, not a power-three-halves ratio. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.GrowingPrefixRN
open Common Common.Followup CompactCoefficient NativePrefixUniform

theorem xiCrit_pos : 0<xiCrit := by rw [←legacy_xi]; exact WP.V5.BC.criticalXi_pos

theorem normalized_coefficient_pos (N : ℕ) (hN : 0 < N) (θ : SpineType) :
    0<normalizedTreeCoefficient N θ.val := by
  have ha : 0<(treeCoefficient N θ.val).toReal := by
    rw [←legacy_treeCoefficient]
    exact ENNReal.toReal_pos (WP.V5.BC.treeCoefficient_pos θ.val N θ.property hN).ne'
      (WP.V5.BC.treeCoefficient_lt_top θ.val N).ne
  have hNR : (0:ℝ)< N := by exact_mod_cast hN
  unfold normalizedTreeCoefficient
  exact div_pos (mul_pos (pow_pos xiCrit_pos _) ha)
    (mul_pos (mul_pos (H_pos_valid θ) coefficientConstant_pos) (Real.rpow_pos_of_pos hNR _))

theorem marked_size_factor (m N : ℝ) (hm : 0 < m) (hN : 0 < N) :
    (m/N)*(m^(-((3:ℝ)/2))/N^(-((3:ℝ)/2)))=Real.sqrt (N/m) := by
  have hx : 0 < m/N := div_pos hm hN
  calc
    _ = (m/N)^(1:ℝ)*(m/N)^(-((3:ℝ)/2)) := by simp only [Real.div_rpow hm.le hN.le,Real.rpow_one]
    _ = (m/N)^(-((1:ℝ)/2)) := by rw [←Real.rpow_add hx]; norm_num
    _ = ((m/N)^(-1:ℝ))^((1:ℝ)/2) := by rw [←Real.rpow_mul hx.le]; norm_num
    _ = _ := by rw [Real.rpow_neg_one,inv_div,Real.sqrt_eq_rpow]

theorem prefixRN_toReal_factor (θ : SpineType) (N h : ℕ) (hN : 0 < N) (p : PrefixData h)
    (hp : PrefixAdmissible θ.val h p) (hm : prefixMass h p< N) :
    (prefixRNDensity θ.val N h p).toReal=
      Real.sqrt ((N:ℝ)/((N-prefixMass h p:ℕ):ℝ))*
        normalizedTreeCoefficient (N-prefixMass h p) (prefixTerminal θ.val h p)/
          normalizedTreeCoefficient N θ.val := by
  let m := N-prefixMass h p
  let β := prefixTerminal θ.val h p
  have hb : β∈Ico (0:ℝ) Real.pi := prefix_admissible_terminal h θ.val p hp
  have hmN : 0 < m := by dsimp [m]; omega
  have hmR : (0:ℝ)< m := by exact_mod_cast hmN
  have hNR : (0:ℝ)< N := by exact_mod_cast hN
  have hH := H_pos_valid θ
  have hHβ := H_pos_valid ⟨β,hb⟩
  have hc := coefficientConstant_pos
  have hpowm := Real.rpow_pos_of_pos hmR (-((3:ℝ)/2))
  have hpown := Real.rpow_pos_of_pos hNR (-((3:ℝ)/2))
  have hn := normalized_coefficient_pos N hN θ
  rw [prefixRNDensity,ite_eq_left ⟨hp,hm⟩]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_natCast,ENNReal.toReal_ofReal xiCrit_pos.le,ENNReal.toReal_ofReal hH.le,
    ENNReal.toReal_ofReal (show 0≤H (prefixTerminal θ.val h p) from hHβ.le)]
  change ((m:ℝ)/(N:ℝ))*((xiCrit^m*(treeCoefficient m β).toReal/H β)/
    (xiCrit^N*(treeCoefficient N θ.val).toReal/H θ.val))=_
  rw [←marked_size_factor (m:ℝ) (N:ℝ) hmR hNR]
  unfold normalizedTreeCoefficient at hn ⊢
  have haN : 0<(treeCoefficient N θ.val).toReal := by
    rw [←legacy_treeCoefficient]
    exact ENNReal.toReal_pos (WP.V5.BC.treeCoefficient_pos θ.val N θ.property hN).ne'
      (WP.V5.BC.treeCoefficient_lt_top θ.val N).ne
  have han : xiCrit^N*(treeCoefficient N θ.val).toReal≠0 :=
    (mul_pos (pow_pos xiCrit_pos _) haN).ne'
  dsimp only [m,β] at *
  field_simp [hH.ne',hHβ.ne',hc.ne',hpowm.ne',hpown.ne',han]

end WP.V5.Brownian.BC.GrowingPrefixRN


/-! Own lower bound on the essential marked-prefix RN formula. The original
m/N factor makes the size factor >=1, which is also useful at depth δ sqrt N. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace WP.V5.Brownian.BC.GrowingPrefixRN
open Common Common.Followup CompactCoefficient NativePrefixUniform

theorem measurableSet_prefixAdmissible (θ : ℝ) (h : ℕ) :
    MeasurableSet {p : PrefixData h | PrefixAdmissible θ h p} :=
  (measurableSet_prefixAdmissible_joint h).preimage (measurable_const.prodMk measurable_id)

theorem prefix_ae_admissible (θ : SpineType) (h : ℕ) :
    ∀ᵐ p ∂prefixMeasure h θ.val,PrefixAdmissible θ.val h p := by
  obtain ⟨S⟩ := classical_spine_source_exists θ
  rw [←S.cylinders h]
  exact (ae_map_iff (measurable_spinePrefix θ h).aemeasurable (measurableSet_prefixAdmissible θ.val h)).mpr
    (Eventually.of_forall (source_prefix_admissible h θ))

theorem prefixRN_cap_lower (θ : SpineType) (N h : ℕ) (hN : 0 < N) (p : PrefixData h)
    (hp : PrefixAdmissible θ.val h p) (hm : prefixMass h p< N)
    (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (herr : remainingError θ.val N h p≤η) (hroot : normalizedTreeCoefficient N θ.val≤1+η) :
    ENNReal.ofReal ((1-η)/(1+η))≤ min (prefixRNDensity θ.val N h p) 1 := by
  let m := N-prefixMass h p
  have hmN : 0 < m := by dsimp [m]; omega
  have hmR : (0:ℝ)< m := by exact_mod_cast hmN
  have hmle : (m:ℝ)≤(N:ℝ) := by exact_mod_cast (Nat.sub_le N (prefixMass h p))
  have hsqrt : 1≤Real.sqrt ((N:ℝ)/(m:ℝ)) := by
    have hd : 1≤(N:ℝ)/(m:ℝ) := (one_le_div hmR).mpr hmle
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd
  have hn := normalized_coefficient_pos N hN θ
  have hb := prefix_admissible_terminal h θ.val p hp
  have hc : 0≤(1-η)/(1+η) := div_nonneg (by linarith) (by linarith)
  have hcle : (1-η)/(1+η)≤1 := (div_le_one (by linarith : 0<1+η)).mpr (by linarith)
  have hv : 1-η≤normalizedTreeCoefficient m (prefixTerminal θ.val h p) := by
    have he := abs_le.mp herr
    linarith [he.1]
  have hv0 : 0≤normalizedTreeCoefficient m (prefixTerminal θ.val h p) := by linarith
  have hnum : (1-η)/(1+η)*normalizedTreeCoefficient N θ.val≤
      Real.sqrt ((N:ℝ)/(m:ℝ))*normalizedTreeCoefficient m (prefixTerminal θ.val h p) := by
    calc
      _ ≤ (1-η)/(1+η)*(1+η) := mul_le_mul_of_nonneg_left hroot hc
      _ = 1-η := div_mul_cancel₀ _ (by linarith)
      _ ≤ normalizedTreeCoefficient m (prefixTerminal θ.val h p) := hv
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrt hv0
  have hR : (1-η)/(1+η)≤(prefixRNDensity θ.val N h p).toReal := by
    rw [prefixRN_toReal_factor θ N h hN p hp hm]
    exact (le_div_iff₀ hn).mpr hnum
  apply le_min
  · exact (ENNReal.ofReal_le_ofReal hR).trans ENNReal.ofReal_toReal_le
  · simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hcle

end WP.V5.Brownian.BC.GrowingPrefixRN

