import Papers.WP.Proof.Spectral.Huang.AmbientZeroAtom.Cutoff
import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Source
import Papers.WP.Proof.Spectral.ActualLowEnergyTailMean.Complete

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.AmbientZeroAtom
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral.CuspDominated WP.V5.Spectral.PhysicalEnergy
open WP.V5.Spectral.CriticalMeanProof
open MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported

/-- Internal transfer for the SAME source limit. The actual all-genus count
estimate is applied inside the proof; no count estimate is a premise. -/
theorem source_limit_closed_prefix_and_zero_atom
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) {hc : CompleteAmbient A}
    (B : SourceBundle A hc) (W : ClassicalWPSource B)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (D : ClassicalBorderedWPSource W M)
    (Top : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H Top)
    (AC : AmbientCurveCompatibility A Top)
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
    (hGraph : SourceGraphCertificates W)
    (nu : Measure ActualOperator.LowEnergy)
    (hLaw : CuspPhysicalLimitAt S (fun _ => 0) (fun i => i+3) nu) :
    nu {e | e.val = 0} = 0 ∧
    ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧ t0 < 1/4 ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ t0 →
        nu {e | e.val ≤ t} ≤ ENNReal.ofReal (C * Real.sqrt t) := by
  obtain ⟨r0,hr0,hr04,hCount⟩ :=
    ActualLowMean.actual_uniform_low_energy_tail Top A AC B W hGraph S RH MI D.slices M D.native
  obtain ⟨C,hC,n0,hCn⟩ := hCount 1 (by norm_num)
  let : IsLocallyFiniteMeasure nu := hLaw.2.1
  have hs (i : ℕ) : Stable 0 (i+3) := by unfold Stable; omega
  have hn : Tendsto (fun i : ℕ => i+3) atTop atTop := tendsto_add_atTop_nat 3
  have hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G 0 (i+3)) :=
    Eventually.of_forall (fun i => SharpFirstMoment.positive_cusps_probability G 0 (i+3) (hs i) (by omega))
  have hpos : ∀ᶠ i in atTop, 0 < ((i+3 : ℕ) : ℝ) :=
    Eventually.of_forall (fun i => by positivity)
  have hbound : ∀ r : ℝ, 0 < r → r ≤ r0 → r < 1/4 →
      ∀ F : C_c(ActualOperator.LowEnergy, ℝ),
        (∀ e, 0 ≤ F e ∧ F e ≤ 1) → (∀ e, r ≤ e.val → F e = 0) →
        (∫ e, F e ∂nu) ≤ C * Real.sqrt r := by
    intro r hr hrr _hr4 F hF hzero
    obtain ⟨hI,hL⟩ := hLaw.2.2 F
    have hActualI : ∀ᶠ i in atTop,
        Integrable (fun X : G.Moduli 0 (i+3) (fun _=>0) =>
          (∫ e, F e ∂ActualOperator.lowEnergyMeasure
            (sourceLift W 0 (i+3) (hs i) X).group (hGraph 0 (i+3) (hs i) X)) /
              ((i+3 : ℕ) : ℝ)) (wpProbability G 0 (i+3)) := by
      simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hI
    have hActualL : Tendsto (fun i => ∫ X : G.Moduli 0 (i+3) (fun _=>0),
        |(∫ e, F e ∂ActualOperator.lowEnergyMeasure
          (sourceLift W 0 (i+3) (hs i) X).group (hGraph 0 (i+3) (hs i) X)) /
            ((i+3 : ℕ) : ℝ) - (∫ e, F e ∂nu)| ∂wpProbability G 0 (i+3)) atTop (𝓝 0) := by
      simpa only [WP.V5.AmbientMultiplicity.actual_integral_eq_original_energy_statistic S A RH B W hGraph] using hL
    apply cutoff_integral_le_of_l1_count
      (fun i => wpProbability G 0 (i+3))
      (fun i X => ActualOperator.lowEnergyMeasure (sourceLift W 0 (i+3) (hs i) X).group
        (hGraph 0 (i+3) (hs i) X))
      (fun i => ((i+3 : ℕ) : ℝ)) hpos hprob nu r C F
      (fun e => (hF e).2) hzero hActualI hActualL
    filter_upwards [hn.eventually_ge_atTop n0] with i hi
    exact hCn 0 (i+3) (hs i) (by simp only [Nat.cast_zero,one_mul]; positivity) hi r hr hrr
  have hzero : nu {e | e.val = 0} = 0 :=
    LowTailTransfer.no_zero_atom_of_cutoff_sqrt_bounds nu C r0 hr0 hbound
  refine ⟨hzero,C * Real.sqrt 2,r0/2,mul_pos hC (Real.sqrt_pos.2 (by norm_num)),
    half_pos hr0,lt_trans (half_lt_self hr0) hr04,?_⟩
  intro t ht htt
  by_cases hp : 0 < t
  · have htr : 2*t ≤ r0 := by linarith
    have ht4 : 2*t < 1/4 := htr.trans_lt hr04
    obtain ⟨F,hF,hone,hvanish⟩ := LowTailTransfer.physical_prefix_cutoff t (2*t) (by linarith) ht4
    have hi := hbound (2*t) (by positivity) htr ht4 F hF hvanish
    have hm := (LowTailTransfer.prefix_mass_le_cutoff_integral nu t F (fun e => (hF e).1) hone).trans
      (ENNReal.ofReal_le_ofReal hi)
    simpa only [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_assoc] using hm
  · have ht0 : t=0 := le_antisymm (le_of_not_gt hp) ht
    have he : {e : ActualOperator.LowEnergy | e.val ≤ (0:ℝ)} = {e | e.val=0} := by
      ext e
      exact ⟨fun h => le_antisymm h e.property.1,fun h => h.le⟩
    simp only [ht0,he,hzero,Real.sqrt_zero,mul_zero,ENNReal.ofReal_zero,le_refl]

end WP.V5.AmbientZeroAtom
