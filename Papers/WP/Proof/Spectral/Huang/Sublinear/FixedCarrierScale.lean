import Papers.WP.Proof.Spectral.Huang.Sublinear.ActualCarrierTails
import Papers.WP.Proof.Spectral.Huang.Sublinear.FixedCarrierBoundary
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.FibreIntegrable

/-! The sublinear bound for the original bounded edge integrals. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral

open WP WP.External RetainedProof MeasureTheory Finset Set Real Filter
open scoped Asymptotics BigOperators _root_.Topology

universe u v w

theorem eventually_fixed_carrier_budget {ι : Type*} {l : Filter ι}
    (g n : ι → ℕ) (hg : Tendsto g l atTop)
    (hd : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) l (𝓝 0))
    (C : ℝ) (hC : 0 < C) (d : ℕ) :
    ∀ᶠ i in l, C * ((n i + d : ℕ) : ℝ) ≤ g i := by
  have hsmall := hd.eventually (gt_mem_nhds (one_div_pos.mpr (by positivity : 0 < 2 * C)))
  have hgReal : Tendsto (fun i => (g i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hg
  filter_upwards [hsmall, hgReal.eventually (eventually_ge_atTop (2 * C * (d : ℝ))),
    hg.eventually (eventually_ge_atTop 1)] with i hratio hconstant hgi
  have hgiPos : 0 < (g i : ℝ) := by exact_mod_cast (show 0 < g i by omega)
  have hrate := (div_lt_div_iff₀ hgiPos (by positivity : 0 < 2 * C)).mp hratio
  push_cast
  nlinarith

/-- The actual unweighted boundary integral of every fixed pattern of
complexity at least two is little-o of the microscopic scale. -/
theorem sublinear_fixed_carrier_kernel_integral_isLittleO
    {ι : Type*} {l : Filter ι} (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ι → ℕ) (hg : Tendsto g l atTop) (hn : Tendsto n l atTop)
    (hd : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) l (𝓝 0))
    (h a k : ℕ) (p : CarrierPattern k) (hk : 1 ≤ k) (hs : Stable h (a + k))
    (hm : 2 ≤ carrierComplexity h a k) (T : ℝ) (hT : 0 ≤ T) :
    (fun i => ∫ y in edgeSupport p T, actualCarrierKernel G p (g i) (n i) h a (p.slotLengths y))
      =o[l] (fun i => (n i : ℝ) ^ 2 / (g i : ℝ)) := by
  obtain ⟨C, n₀, A, hC, _, _, hWeight⟩ := sublinear_pattern_weight_unfiltered
  let m := carrierComplexity h a k
  let Cm : ℝ := ((A * (m + m) : ℕ) : ℝ) ^ (A * (m + m))
  let S (i : ι) := ((n i : ℝ) ^ 2 / g i) * ((n i : ℝ) / g i) ^ (m - 1)
  have hbig :
      (fun i => ∫ y in edgeSupport p T, actualCarrierKernel G p (g i) (n i) h a (p.slotLengths y))
        =O[l] S := by
    refine Asymptotics.IsBigO.of_bound
      (((1 + 2 * T) ^ k * exp (2 * T) * Cm) * (2 * T) ^ Fintype.card p.Edge) ?_
    filter_upwards [eventually_fixed_carrier_budget g n hg hd C (by linarith) ((m + m) ^ 2),
      hn.eventually (eventually_ge_atTop n₀)] with i hgi hni
    have hS : 0 ≤ S i := by positivity
    have hW : 0 ≤ Cm * S i := by positivity
    have hw := hWeight P G (g i) (n i) h a k p (by omega) hni hgi
    have hi := actual_bounded_carrier_kernel_integral (G := G) p (g i) (n i) h a hk hs
      T (Cm * S i) hT hW hw
    rw [Real.norm_of_nonneg hi.2.1, Real.norm_of_nonneg hS]
    exact hi.2.2.trans_eq (by ring)
  exact hbig.trans_isLittleO
    (WP.V5.RootFunctional.sublinear_fixed_carrier_scale_isLittleO g n m hm hd)

/-- The original normalized signed carrier integral enjoys the same
fixed-type sublinear estimate. This is the filling-fibre contribution to
the orbital expansion. -/
private theorem sublinear_fixed_carrier_orbital_integral_of_bound
    {ι : Type*} {l : Filter ι} (P : PsiTheory) {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H)
    (hOrbital : BoundedCarrierOrbitalIntegral A)
    (g n : ι → ℕ) (hg : Tendsto g l atTop) (hn : Tendsto n l atTop)
    (hd : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) l (𝓝 0))
    (h a k : ℕ) (hk : 1 ≤ k) (hs : Stable h (a + k)) (hm : 2 ≤ carrierComplexity h a k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    (fun i => huangCarrierIntegral G A.bordered (g i) (n i) h a k hs f T)
      =o[l] (fun i => (n i : ℝ) ^ 2 / (g i : ℝ)) := by
  obtain ⟨C, n₀, Ac, hC, _, _, hWeight⟩ := sublinear_pattern_weight_unfiltered
  obtain ⟨K, _, hInt⟩ := hOrbital
  let m := carrierComplexity h a k
  let Cm : ℝ := ((Ac * (m + m) : ℕ) : ℝ) ^ (Ac * (m + m))
  let S (i : ι) := ((n i : ℝ) ^ 2 / g i) * ((n i : ℝ) / g i) ^ (m - 1)
  have hBigO : (fun i => huangCarrierIntegral G A.bordered (g i) (n i) h a k hs f T) =O[l] S := by
    refine Asymptotics.IsBigO.of_bound
      (((k.factorial : ℝ)⁻¹ * Fintype.card (CarrierPattern k)) *
        (K * (m : ℝ) * (1 + T) * exp T * B * (((1 + 2 * T) ^ k * exp (2 * T)) * Cm) *
          (1 + 2 * T) ^ k)) ?_
    filter_upwards [eventually_fixed_carrier_budget g n hg hd C (by linarith) ((m + m) ^ 2),
      hn.eventually (eventually_ge_atTop n₀)] with i hgi hni
    have hS : 0 ≤ S i := by positivity
    have hW : 0 ≤ Cm * S i := by positivity
    have hSmall : 1 ≤ m := (by omega : 1 ≤ 2).trans hm
    have hi := hInt (g i) (n i) h a k hk hs f T B (Cm * S i) hf hW
      (fun p => hWeight P G (g i) (n i) h a k p hSmall hni hgi)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hS]
    exact hi.trans_eq (by simp only [m]; ring)
  exact hBigO.trans_isLittleO
    (WP.V5.RootFunctional.sublinear_fixed_carrier_scale_isLittleO g n m hm hd)

theorem sublinear_fixed_carrier_orbital_integral_isLittleO
    {ι : Type*} {l : Filter ι} (P : PsiTheory) {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H)
    (g n : ι → ℕ) (hg : Tendsto g l atTop) (hn : Tendsto n l atTop)
    (hd : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) l (𝓝 0))
    (h a k : ℕ) (hk : 1 ≤ k) (hs : Stable h (a + k)) (hm : 2 ≤ carrierComplexity h a k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    (fun i => huangCarrierIntegral G A.bordered (g i) (n i) h a k hs f T)
      =o[l] (fun i => (n i : ℝ) ^ 2 / (g i : ℝ)) :=
  sublinear_fixed_carrier_orbital_integral_of_bound P A
    (actual_bounded_carrier_orbital_integral A) g n hg hn hd h a k hk hs hm f T B hf

open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- The original signed carrier integral on the specified common bordered
WP source, with the same fibres and the same microscopic scale. -/
theorem sublinear_fixed_carrier_orbital_integral_of_native_bordered_source
    {ι : Type*} {l : Filter ι} (P : PsiTheory) {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H)
    (SB : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource SB)
    (D : ClassicalBorderedWPSource W A.bordered)
    (g n : ι → ℕ) (hg : Tendsto g l atTop) (hn : Tendsto n l atTop)
    (hd : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) l (𝓝 0))
    (h a k : ℕ) (hk : 1 ≤ k) (hs : Stable h (a + k)) (hm : 2 ≤ carrierComplexity h a k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    (fun i => huangCarrierIntegral G A.bordered (g i) (n i) h a k hs f T)
      =o[l] (fun i => (n i : ℝ) ^ 2 / (g i : ℝ)) :=
  sublinear_fixed_carrier_orbital_integral_of_bound P A
    (actual_bounded_carrier_orbital_integral_of_weighted_fibre A
      (NormalBorderedRetained.actual_weighted_fibre_integrable A SB W D))
    g n hg hn hd h a k hk hs hm f T B hf

end WP.V5.Spectral
