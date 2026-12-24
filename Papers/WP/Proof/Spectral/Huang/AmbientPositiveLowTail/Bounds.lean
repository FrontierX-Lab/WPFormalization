import Papers.WP.Proof.Spectral.Huang.AmbientZeroAtom.Cutoff
import Papers.WP.Proof.Spectral.Huang.AmbientPositiveDensity.Physical
import Papers.WP.Proof.Spectral.ActualLowEnergyTailMean.Complete

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.AmbientPositiveLowTail
open WP WP.External WP.V5.Spectral WP.V5.AmbientSpectral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open PositiveDensityLimit PhysicalFamily AmbientPositive
open MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported

/-- Internal SAME-family transfer. The family law is discharged by the actual
source producer in Source; the count estimate is produced inside this proof. -/
theorem positive_family_closed_prefix_and_zero_atoms
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) {hc : CompleteAmbient A}
    (B : SourceBundle A hc) (W : ClassicalWPSource B)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (D : ClassicalBorderedWPSource W M)
    (Top : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H Top)
    (AC : AmbientCurveCompatibility A Top)
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
    (hGraph : SourceGraphCertificates W)
    (nu : PositiveDensity → WP.Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
    (hnu : AmbientActualFamilyProperty A B W hGraph nu) :
    (∀ lam : PositiveDensity, (nu lam).toMeasure {e | e.val = 0} = 0) ∧
    ∃ t0 : ℝ, 0 < t0 ∧ t0 < 1/4 ∧
      ∀ alpha : ℝ, 0 < alpha → ∃ C : ℝ, 0 < C ∧
        ∀ lam : PositiveDensity, 1/alpha ≤ lam.val →
          ∀ t : ℝ, 0 ≤ t → t ≤ t0 →
            ((ENNReal.ofReal lam.val)⁻¹ • (nu lam).toMeasure) {e | e.val ≤ t} ≤
              ENNReal.ofReal (C * Real.sqrt t) := by
  obtain ⟨r0,hr0,hr04,hCount⟩ :=
    ActualLowMean.actual_uniform_low_energy_tail Top A AC B W hGraph S RH MI D.slices M D.native
  have hBound : ∀ alpha : ℝ, 0 < alpha → ∃ C : ℝ, 0 < C ∧
      ∀ lam : PositiveDensity, 1/alpha ≤ lam.val →
        ∀ r : ℝ, 0 < r → r ≤ r0 →
          ∀ F : C_c(ActualOperator.LowEnergy, ℝ),
            (∀ e, 0 ≤ F e ∧ F e ≤ 1) → (∀ e, r ≤ e.val → F e = 0) →
              (∫ e, F e ∂(nu lam).toMeasure) ≤ (C * lam.val) * Real.sqrt r := by
    intro alpha ha
    obtain ⟨C,hC,n0,hCn⟩ := hCount (2*alpha) (by positivity)
    refine ⟨C,hC,?_⟩
    intro lam hlam r hr hrr F hF hzero
    have hgs (i : ℕ) : 0 < (referenceGenus i : ℝ) := by dsimp [referenceGenus]; positivity
    have hs (i : ℕ) : Stable (referenceGenus i) (referenceCusps lam i) := by
      unfold Stable referenceGenus; omega
    have hd := reference_density_tendsto lam
    have hn := WP.V5.Stage1.LeadingLimit.cusps_tendsto_of_positive_density
      referenceGenus (referenceCusps lam) referenceGenus_tendsto lam.val lam.property hd
    have hprob := eventual_actual_wp_probability G referenceGenus (referenceCusps lam)
      referenceGenus_tendsto lam.val lam.property hd
    have hInv : Tendsto (fun i => (referenceGenus i : ℝ) / (referenceCusps lam i : ℝ))
        atTop (𝓝 (1/lam.val)) := by
      simpa only [inv_div,one_div] using hd.inv₀ lam.property.ne'
    have hla : 1/lam.val ≤ alpha := by
      have h := (div_le_iff₀ ha).mp hlam
      exact (div_le_iff₀ lam.property).mpr (by nlinarith)
    have hDomain : ∀ᶠ i in atTop,
        (referenceGenus i : ℝ) ≤ (2*alpha) * (referenceCusps lam i : ℝ) := by
      filter_upwards [(tendsto_order.1 hInv).2 (2*alpha) (by linarith),
        hn.eventually_ge_atTop 1] with i hi hni
      exact ((div_lt_iff₀ (by exact_mod_cast hni : 0 < (referenceCusps lam i : ℝ))).mp hi).le
    obtain ⟨hI,hL⟩ := hnu lam referenceGenus (referenceCusps lam) referenceGenus_tendsto hd F
    have hI' : ∀ᶠ i in atTop,
        Integrable (fun X : G.Moduli (referenceGenus i) (referenceCusps lam i) (fun _=>0) =>
          (∫ e, F e ∂ActualOperator.lowEnergyMeasure
            (sourceLift W (referenceGenus i) (referenceCusps lam i) (hs i) X).group
            (hGraph (referenceGenus i) (referenceCusps lam i) (hs i) X)) / (referenceGenus i : ℝ))
          (wpProbability G (referenceGenus i) (referenceCusps lam i)) := by
      filter_upwards [hI] with i hi
      exact hi (hs i)
    have hL' : Tendsto (fun i => ∫ X : G.Moduli (referenceGenus i) (referenceCusps lam i) (fun _=>0),
        |(∫ e, F e ∂ActualOperator.lowEnergyMeasure
          (sourceLift W (referenceGenus i) (referenceCusps lam i) (hs i) X).group
          (hGraph (referenceGenus i) (referenceCusps lam i) (hs i) X)) / (referenceGenus i : ℝ) -
            (∫ e, F e ∂(nu lam).toMeasure)| ∂wpProbability G (referenceGenus i) (referenceCusps lam i))
        atTop (𝓝 0) := by
      apply tendsto_order.2
      constructor
      · intro c hc
        exact Eventually.of_forall (fun i => hc.trans_le (integral_nonneg (fun _ => abs_nonneg _)))
      · intro eps heps
        filter_upwards [hL eps heps] with i hi
        exact hi (hs i)
    apply WP.V5.AmbientZeroAtom.cutoff_integral_le_of_l1_count
      (fun i => wpProbability G (referenceGenus i) (referenceCusps lam i))
      (fun i X => ActualOperator.lowEnergyMeasure
        (sourceLift W (referenceGenus i) (referenceCusps lam i) (hs i) X).group
        (hGraph (referenceGenus i) (referenceCusps lam i) (hs i) X))
      (fun i => (referenceGenus i : ℝ)) (Eventually.of_forall hgs) hprob
      (nu lam).toMeasure r (C*lam.val) F (fun e => (hF e).2) hzero hI' hL'
    filter_upwards [hDomain,hn.eventually_ge_atTop n0] with i hdi hni
    have h := hCn (referenceGenus i) (referenceCusps lam i) (hs i) hdi hni r hr hrr
    have hfloor : (referenceCusps lam i : ℝ) ≤ lam.val * (referenceGenus i : ℝ) :=
      Nat.floor_le (mul_nonneg lam.property.le (Nat.cast_nonneg _))
    have hdom : C * (referenceCusps lam i : ℝ) * Real.sqrt r ≤
        (C*lam.val) * (referenceGenus i : ℝ) * Real.sqrt r := by
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor hC.le) (Real.sqrt_nonneg r)]
    exact ⟨h.1,h.2.1,h.2.2.1.trans hdom,h.2.2.2.trans (ENNReal.ofReal_le_ofReal hdom)⟩
  have hzero : ∀ lam : PositiveDensity, (nu lam).toMeasure {e | e.val = 0} = 0 := by
    intro lam
    let : IsLocallyFiniteMeasure (nu lam).toMeasure := (nu lam).locallyFinite
    obtain ⟨C,hC,hcut⟩ := hBound (1/lam.val) (one_div_pos.mpr lam.property)
    apply LowTailTransfer.no_zero_atom_of_cutoff_sqrt_bounds (nu lam).toMeasure (C*lam.val) r0 hr0
    intro r hr hrr _hr4 F hF hvan
    exact hcut lam (by simp [one_div]) r hr hrr F hF hvan
  refine ⟨hzero,r0/2,half_pos hr0,lt_trans (half_lt_self hr0) hr04,?_⟩
  intro alpha ha
  obtain ⟨C,hC,hcut⟩ := hBound alpha ha
  refine ⟨C*Real.sqrt 2,mul_pos hC (Real.sqrt_pos.2 (by norm_num)),?_⟩
  intro lam hlam t ht htt
  let : IsLocallyFiniteMeasure (nu lam).toMeasure := (nu lam).locallyFinite
  by_cases hp : 0 < t
  · have htr : 2*t ≤ r0 := by linarith
    have ht4 : 2*t < 1/4 := htr.trans_lt hr04
    obtain ⟨F,hF,hone,hvan⟩ := LowTailTransfer.physical_prefix_cutoff t (2*t) (by linarith) ht4
    have hi := hcut lam hlam (2*t) (by positivity) htr F hF hvan
    have hm := (LowTailTransfer.prefix_mass_le_cutoff_integral (nu lam).toMeasure t F
      (fun e => (hF e).1) hone).trans (ENNReal.ofReal_le_ofReal hi)
    rw [Measure.smul_apply]
    calc
      _ ≤ (ENNReal.ofReal lam.val)⁻¹ * ENNReal.ofReal ((C*lam.val)*Real.sqrt (2*t)) :=
        mul_le_mul_right hm _
      _ = ENNReal.ofReal ((C*Real.sqrt 2)*Real.sqrt t) := by
        rw [show (C*lam.val)*Real.sqrt (2*t) = lam.val*(C*Real.sqrt (2*t)) by ring,
          ENNReal.ofReal_mul lam.property.le,←mul_assoc,
          ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr lam.property)) ENNReal.ofReal_ne_top,
          one_mul,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1; ring
  · have ht0 : t=0 := le_antisymm (le_of_not_gt hp) ht
    have he : {e : ActualOperator.LowEnergy | e.val ≤ (0:ℝ)} = {e | e.val=0} := by
      ext e; exact ⟨fun h => le_antisymm h e.property.1,fun h => h.le⟩
    simp only [ht0,Measure.smul_apply,he,hzero lam,smul_eq_mul,mul_zero,Real.sqrt_zero,ENNReal.ofReal_zero,le_refl]

end WP.V5.Spectral.AmbientPositiveLowTail
