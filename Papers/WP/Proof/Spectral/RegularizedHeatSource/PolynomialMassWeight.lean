import Papers.WP.Proof.Spectral.RegularizedHeatSource.PolynomialMassHeat
import Mathlib.Analysis.PSeries

/-! Polynomial growth of a positive measure yields inverse-power
integrability for the compact Abel cutoffs and their smooth limits. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Stage1.RegularizedHeat

/-- A polynomial measure growth bound suffices for an inverse-power
weight of any order exceeding the growth exponent by two. -/
theorem polynomial_mass_inverse_square_weight
    (ν : Measure ℝ) (hNeg : ν (Iio 0)=0) (C : ℝ) (hC : 0≤C) (d : ℕ)
    (hMass : ∀ n : ℕ,ν (Icc 0 ((n:ℝ)+1))≤ENNReal.ofReal (C*((n:ℝ)+1)^d)) :
    Integrable (fun x : ℝ => (1+max 0 x)^(-(d:ℤ)-2)) ν := by
  let J (n : ℕ) : Set ℝ := Ico (n:ℝ) ((n:ℝ)+1)
  have hJ : (⋃ n,J n)=Ici 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact (Nat.cast_nonneg n).trans hn.1
    · intro hx
      exact mem_iUnion.mpr ⟨⌊x⌋₊,Nat.floor_le hx,Nat.lt_floor_add_one x⟩
  have hDisj : Pairwise (fun i j => Disjoint (J i) (J j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    have hNext {m n : ℕ} (h : m<n) : (m:ℝ)+1≤n := by exact_mod_cast h
    rcases lt_or_gt_of_ne hij with h|h
    · exact (not_lt_of_ge ((hNext h).trans hj.1)) hi.2
    · exact (not_lt_of_ge ((hNext h).trans hi.1)) hj.2
  let w (x : ℝ) := ((1+max 0 x)^(d+2:ℕ))⁻¹
  have hW : (fun x : ℝ => (1+max 0 x)^(-(d:ℤ)-2))=w := by
    funext x
    dsimp [w]
    have h : -(d:ℤ)-2=-((d+2:ℕ):ℤ) := by push_cast; ring
    rw [h,zpow_neg,zpow_natCast]
  rw [hW]
  have hw (x : ℝ) : 0<w x := by dsimp [w]; positivity
  refine ⟨(show Continuous w by
    exact ((continuous_const.add (continuous_const.max continuous_id)).pow _).inv₀
      (fun x => pow_ne_zero _ (by change (1:ℝ)+max 0 x≠0; linarith [le_max_left (0:ℝ) x]))).aestronglyMeasurable,?_⟩
  have hAE : ∀ᵐ x ∂ν,x∈Ici (0:ℝ) := by
    rw [ae_iff]
    change ν {x : ℝ | ¬0≤x}=0
    convert hNeg using 2
    ext x
    exact not_le
  change ∫⁻ x,‖w x‖ₑ ∂ν<⊤
  simp_rw [←ofReal_norm,Real.norm_of_nonneg (hw _).le]
  rw [←Measure.restrict_eq_self_of_ae_mem hAE,←hJ,lintegral_iUnion (fun _ => measurableSet_Ico) hDisj]
  have hTerm (n : ℕ) : (∫⁻ x in J n,ENNReal.ofReal (w x) ∂ν)≤
      ENNReal.ofReal (C/((n:ℝ)+1)^2) := by
    have hn : 0<((n:ℝ)+1) := by positivity
    let dN := (((n:ℝ)+1)^(d+2))⁻¹
    have hDN : 0≤dN := by dsimp [dN]; positivity
    have hRow (x : ℝ) (hx : x∈J n) : w x≤dN := by
      have hx₀ : 0≤x := (Nat.cast_nonneg _).trans hx.1
      unfold w dN
      rw [max_eq_right hx₀]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ hn.le (by linarith [hx.1]) _
    calc
      _ ≤ ∫⁻ x in J n,ENNReal.ofReal dN ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet (J n) from measurableSet_Ico)] with x hx
        exact ENNReal.ofReal_le_ofReal (hRow x hx)
      _ = ENNReal.ofReal dN*ν (J n) := by simp
      _ ≤ ENNReal.ofReal dN*ENNReal.ofReal (C*((n:ℝ)+1)^d) := by
        apply mul_le_mul_right
        exact (measure_mono (show J n⊆Icc (0:ℝ) ((n:ℝ)+1) from
          fun x hx => ⟨(Nat.cast_nonneg _).trans hx.1,hx.2.le⟩)).trans (hMass n)
      _ = _ := by
        rw [←ENNReal.ofReal_mul hDN]
        dsimp [dN]
        congr 1
        rw [pow_add]
        field_simp [hn.ne']
  have hSq : Summable (fun n : ℕ => (((n:ℝ)+1)^ (-(2:ℤ)))) := by
    have ht := (Real.summable_nat_pow_inv.mpr (by decide : (1:ℕ)<2))
    simpa only [zpow_neg,zpow_ofNat,Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr ht
  have hSum : Summable (fun n : ℕ => C/((n:ℝ)+1)^2) := by
    simpa only [zpow_neg,zpow_ofNat,div_eq_mul_inv] using hSq.mul_left C
  exact (ENNReal.tsum_le_tsum hTerm).trans_lt hSum.tsum_ofReal_lt_top

end WP.V5.Stage1.RegularizedHeat
