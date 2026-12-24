import Papers.WP.Proof.Spectral.Huang.LocalRecords.KernelFiniteError

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup Real

lemma huang_order_pos (R:ℕ)(T:ℝ) : 1 ≤ huangOrder R T := by unfold huangOrder;omega
lemma huang_order_ge (R:ℕ)(T:ℝ) : R+1 ≤ huangOrder R T := by unfold huangOrder;omega

lemma constant_power_mono (c C ρ:ℕ)(hc:1 ≤ c)(hρ:1 ≤ ρ)(hC:c ≤ C) :
    (((c*ρ:ℕ):ℝ)^c) ≤ (((C*ρ:ℕ):ℝ)^C) := by
  have hbase : ((c*ρ:ℕ):ℝ) ≤ ((C*ρ:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_right ρ hC
  have hbig : (1:ℝ) ≤ ((C*ρ:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ C*ρ by nlinarith)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase c).trans (pow_le_pow_right₀ hbig hC)

lemma weaker_domain_mono (c C R n g:ℕ)(T:ℝ)(hc:1 ≤ c)(hC:c ≤ C)
    (hdom:((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g) :
    ((c*huangOrder R T:ℕ):ℝ)^c*(n+1:ℝ) ≤ g :=
  (mul_le_mul_of_nonneg_right (constant_power_mono c C _ hc (huang_order_pos R T) hC) (by positivity)).trans hdom

lemma full_cost_power_mono (c C ρ:ℕ)(hc:1 ≤ c)(hρ:1 ≤ ρ)(hC:c ≤ C) :
    (((c*ρ:ℕ):ℝ)^(c*ρ)) ≤ (((C*ρ:ℕ):ℝ)^(C*ρ)) := by
  have hNat : c*ρ ≤ C*ρ := Nat.mul_le_mul_right ρ hC
  have hbase : ((c*ρ:ℕ):ℝ) ≤ ((C*ρ:ℕ):ℝ) := by exact_mod_cast hNat
  have hbig : (1:ℝ) ≤ ((C*ρ:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ C*ρ by nlinarith)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase (c*ρ)).trans
    (pow_le_pow_right₀ hbig hNat)

/-- Source intrinsic complexity/slot budgets on the support cutoff. -/
lemma carrier_order_budgets (h a k R:ℕ)(T:ℝ)(hT:0 ≤ T)(hst:3 ≤ 2*h+a+k)
    (hm:carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊) :
    carrierComplexity h a k ≤ ⌈T⌉₊ ∧
    R+carrierComplexity h a k+1 ≤ huangOrder R T ∧
    k ≤ carrierComplexity h a k+2 ∧ 1 ≤ carrierComplexity h a k := by
  have hfloor : ((⌊2*T/Real.pi⌋₊:ℕ):ℝ) ≤ 2*T/Real.pi := Nat.floor_le (by positivity)
  have hmR : (carrierComplexity h a k:ℝ) ≤ 2*T/Real.pi := by
    calc
      _ ≤ ((⌊2*T/Real.pi⌋₊:ℕ):ℝ) := by exact_mod_cast hm
      _ ≤ _ := hfloor
  have hpi : (2:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hratio : 2*T/Real.pi ≤ T := (div_le_iff₀ Real.pi_pos).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hpi hT])
  have hceilR : (carrierComplexity h a k:ℝ) ≤ (⌈T⌉₊:ℕ) :=
    (hmR.trans hratio).trans (Nat.le_ceil T)
  have hceil : carrierComplexity h a k ≤ ⌈T⌉₊ := by exact_mod_cast hceilR
  unfold carrierComplexity huangOrder at *
  omega

lemma pattern_blocks_order_budget {k:ℕ}(p:CarrierPattern k)(h a R:ℕ)(T:ℝ)(hT:0 ≤ T)
    (hst:3 ≤ 2*h+a+k)(hm:carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊) :
    p.blocks.card ≤ huangOrder R T+1 := by
  have hs := pattern_components_le_slots p
  have hb := carrier_order_budgets h a k R T hT hst hm
  have ho := huang_order_ge R T
  unfold huangOrder at *
  omega

lemma record_length_power_budget {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}
    (r:RetainedRecord p h a R)(T:ℝ)(hT:0 ≤ T)(hst:3 ≤ 2*h+a+k)
    (hm:carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊) :
    k+2*(R-r.val.deficit h a)+2 ≤ 2*huangOrder R T := by
  have hb := carrier_order_budgets h a k R T hT hst hm
  have hd := record_complexity_le_deficit r hst
  have hr := r.property.2.2.2
  omega

end WP.V5.Spectral.RetainedProof
