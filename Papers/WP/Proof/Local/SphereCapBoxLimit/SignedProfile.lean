import Papers.WP.Proof.Local.SphereCapBoxLimit.Domination
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Error
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.FixedCutVolumePolynomial

/-! Absolute L1 convergence of the original shifted genus-zero
coefficient densities on physical edge boxes, before inserting a test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w
open Set Filter MeasureTheory
open scoped Topology BigOperators Classical

namespace WP.V5.Stage1.SphereLimit
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.V5.RootRegularity WP.V5.OuterAssembly

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) {r k : ℕ}

private theorem measurable_cap_boundary_coefficient (m : ℕ) (L : PositiveLengths r → ℝ)
    (hL : Measurable L) (hPos : ∀ y, 0 ≤ L y) :
    Measurable (fun y => PowerSeries.coeff m (boundarySeries P G 0 1 (fun _ => L y))) := by
  simp only [boundarySeries,PowerSeries.coeff_mk,boundaryCoefficient]
  split_ifs with hs
  · let x := fun y : PositiveLengths r => extendBoundaryLengths (1+m) (fun _ : Fin 1 => L y)
    have hx : Measurable x := by
      apply Measurable.of_eval
      intro i
      unfold x extendBoundaryLengths
      split_ifs
      · exact hL
      · exact measurable_const
    have hx0 (y : PositiveLengths r) (i : Fin (1+m)) : 0 ≤ x y i := by
      unfold x extendBoundaryLengths
      split_ifs
      · exact hPos y
      · exact le_rfl
    have hp : (fun y : PositiveLengths r => wpVolume G 0 (1+m) (x y)) =
        fun y => actualBoundaryVolumePolynomial G 0 (1+m) (x y) :=
      funext fun y => wpVolume_eq_actualBoundaryVolumePolynomial G 0 (1+m) hs (x y) (hx0 y)
    have hm : Measurable (fun y : PositiveLengths r => wpVolume G 0 (1+m) (x y)) := by
      rw [hp]
      exact (actualBoundaryVolumePolynomial_continuous G 0 (1+m)).measurable.comp hx
    exact hm.div_const _
  · exact measurable_const

private theorem measurable_cap_product_coefficient (L : PositiveLengths r → Fin k → ℝ)
    (hL : Measurable L) (hPos : ∀ y i, 0 ≤ L y i) (q : Finset (Fin k)) (m : ℕ) :
    Measurable (fun y => PowerSeries.coeff m (∏ i ∈ q, boundarySeries P G 0 1 (fun _ => L y i))) := by
  induction q using Finset.induction_on generalizing m with
  | empty => simpa only [Finset.prod_empty] using measurable_const
  | @insert i q hni ih =>
    simp only [Finset.prod_insert hni,PowerSeries.coeff_mul]
    apply Finset.measurable_sum
    intro p _
    exact (measurable_cap_boundary_coefficient G p.1 (fun y => L y i)
      ((measurable_pi_apply i).comp hL) (fun y => hPos y i)).mul (ih p.2)

def scaledSphereCapDensity (a n : ℕ) (L : Fin k → ℝ) : ℝ :=
  ((n:ℝ)/(2*Real.pi*((n:ℝ)-2)))*
    ((2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
    (PowerSeries.coeff (n-a) (∏ i : Fin k, boundarySeries P G 0 1 (fun _ => L i)) /
      realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1))

def criticalSphereCapDensity (a : ℕ) (L : Fin k → ℝ) : ℝ :=
  (1/(2*Real.pi))*((2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
    (WP.xCritical^((a:ℤ)-1)*∑ i : Fin k, WP.boundaryFactor WP.y₀ (L i)*
      ∏ q ∈ Finset.univ.erase i, (planarCapSeries P G (L q) WP.xCritical).re)

/-- The physical coefficient-density error in W.7 is L1-small uniformly
before inserting the bounded actual signed root fibres. Each length readout
can repeat an edge; the measure integrates the original independent edges. -/
theorem actual_sphere_cap_density_L1 (a : ℕ) (W : ℝ) (hW : 0 ≤ W)
    (L : PositiveLengths r → Fin k → ℝ) (hL : Measurable L) (hPos : ∀ y i, 0 ≤ L y i)
    (hBox : ∀ y ∈ physicalBox r W, ∀ i, L y i ≤ W) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun y => scaledSphereCapDensity G a n (L y)) (orderedLengthMeasure r W)) ∧
      Integrable (fun y => criticalSphereCapDensity G a (L y)) (orderedLengthMeasure r W) ∧
      Tendsto (fun n : ℕ => ∫ y : PositiveLengths r,
        |scaledSphereCapDensity G a n (L y)-criticalSphereCapDensity G a (L y)|
          ∂orderedLengthMeasure r W) atTop (𝓝 0) := by
  let μ := orderedLengthMeasure r W
  let : IsFiniteMeasure μ := finite_orderedLengthMeasure r W
  let dn := fun n y => scaledSphereCapDensity G a n (L y)
  let d := fun y => criticalSphereCapDensity G a (L y)
  have hd (n : ℕ) : Measurable (dn n) := by
    unfold dn scaledSphereCapDensity
    exact ((measurable_cap_product_coefficient G L hL hPos Finset.univ (n-a)).div_const _).const_mul _
  have hpt (y : PositiveLengths r) (hy : y ∈ physicalBox r W) : Tendsto (fun n => dn n y) atTop (𝓝 (d y)) := by
    exact (ambient_sphere_scale_tendsto.mul_const ((2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))).mul
      (actual_shifted_degree_one_convolution P G k a W hW (L y) (fun i => ⟨hPos y i,hBox y hy i⟩))
  have hy : ∀ᵐ y ∂μ, y ∈ physicalBox r W := ae_restrict_mem (measurableSet_physicalBox r W)
  have hm : AEStronglyMeasurable d μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hd n).aestronglyMeasurable)
    exact hy.mono fun y hy => hpt y hy
  obtain ⟨C,hC,N,hCbox⟩ := actual_shifted_product_box_bound P G k a W hW
  let D := (|(1:ℝ)/(2*Real.pi)|+1)*((2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*C
  have hA : ∀ᶠ n : ℕ in atTop, |(n:ℝ)/(2*Real.pi*((n:ℝ)-2))| ≤ |(1:ℝ)/(2*Real.pi)|+1 :=
    (ambient_sphere_scale_tendsto.abs.eventually_lt_const (lt_add_one _)).mono (fun _ h => h.le)
  have hdn : ∀ᶠ n : ℕ in atTop, ∀y ∈ physicalBox r W, |dn n y|≤D := by
    filter_upwards [hA,eventually_ge_atTop N] with n hn hN
    intro y hy
    have hK : 0 ≤ (2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ) := by positivity
    unfold dn scaledSphereCapDensity
    rw [abs_mul,abs_mul,abs_of_nonneg hK]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hn hK)
      (hCbox n hN (L y) (fun i => ⟨hPos y i,hBox y hy i⟩)) (abs_nonneg _) (by positivity)
  have hdB (y) (hy : y ∈ physicalBox r W) : |d y| ≤ D :=
    le_of_tendsto (hpt y hy).abs (hdn.mono fun _ h => h y hy)
  have ht : Tendsto (fun n : ℕ => ∫ y,|dn n y-d y| ∂μ) atTop (𝓝 (∫ _ : PositiveLengths r, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : PositiveLengths r => 2*D)
    · exact Eventually.of_forall (fun n => ((hd n).aestronglyMeasurable.sub hm).norm)
    · filter_upwards [hdn] with n hdn
      filter_upwards [hy] with y hy
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (by linarith [hdn y hy,hdB y hy])
    · exact integrable_const _
    · filter_upwards [hy] with y hy
      simpa only [sub_self,abs_zero] using ((hpt y hy).sub_const (d y)).abs
  refine ⟨?_,?_,by simpa only [integral_zero] using ht⟩
  · filter_upwards [hdn] with n hn
    apply Integrable.of_bound (hd n).aestronglyMeasurable D
    filter_upwards [hy] with y hy
    simpa only [Real.norm_eq_abs] using hn y hy
  · apply Integrable.of_bound hm D
    filter_upwards [hy] with y hy
    simpa only [Real.norm_eq_abs] using hdB y hy

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.TupleIntegral
open WP.V5.SourceSlotRealization WP.V5.ExteriorSource WP.V5.RootFunctional
open WP.V5.NativeRootBudget WP.V5.Stage1.RootLengthBox WP.V5.Stage1.SphereCoefficient WP.V5.RawFibre

variable {G} {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W0) (F : FibreFamily G)
  (hF : ∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
    F a b st L hL R hR j hj f ((S.typeSource a b st).toOriginal L hL (toModuli rho)) =
      WP.V5.ActualSignedFibre.signedFibre
        (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
/-- The exact genus-zero exterior allocations converge uniformly after
inserting the original actual signed root fibre. The limiting coefficient
includes the physical sphere area, the critical cusp shift, and precisely
one cap chosen for the diverging complement. -/
theorem actual_sphere_profile_integral_uniform_w7 {n0 a : ℕ}
    (p : SlotPattern k) (E0 : ExteriorAllocation p 0 n0 0 a) (hr : WP.Stable 0 (a+k))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (hBudget : a+k ≤ rootCap R j+2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ f : BorelWindowTest R j, (∀ y, |f.val y| ≤ 1) →
      let μ := orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
      let y0 (y : PositiveLengths (Fintype.card p.Edge)) :=
        literalExteriorKernel (n:=n) p F 0 0 a hr y R hR j hj f/(2*Real.pi*((n:ℝ)-2))
      let y1 (y : PositiveLengths (Fintype.card p.Edge)) :=
        normalizedFunctional 0 a k (rootIntegralAt p F 0 a hr y R hR j hj f)*
          (∏ e, y.val e)*criticalSphereCapDensity G a (sourceRootLengths p y).val
      Integrable y0 μ ∧ Integrable y1 μ ∧ |(∫ y, y0 y ∂μ)-∫ y, y1 y ∂μ| ≤ ε := by
  let l := Fintype.card p.Edge
  let W := 4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  let μ := orderedLengthMeasure l W
  let L (y : PositiveLengths l) := (sourceRootLengths p y).val
  have hL : Measurable L := measurable_subtype_coe.comp (measurable_sourceRootLengths p)
  have hPos (y : PositiveLengths l) (i : Fin k) : 0 ≤ L y i := ((sourceRootLengths p y).property i).le
  have hBox (y : PositiveLengths l) (hy : y ∈ physicalBox l W) (i : Fin k) : L y i ≤ W := by
    change p.slotLengths (fun e => y.val (edgeLab p e)) i ≤ W
    rw [source_slot_length p (fun _ => 0) (fun t : Fin 0 => Fin.elim0 t)]
    exact hy _
  obtain ⟨hInt,hCrit,hTend⟩ := actual_sphere_cap_density_L1 G a W hW L hL hPos hBox
  obtain ⟨B,hB,hRoot⟩ := actual_root_jacobian_uniform_box_bound W0 S F hF R hR j hj
  have hScaled := hTend.const_mul B
  simp only [mul_zero] at hScaled
  intro ε hε
  filter_upwards [hInt,eventually_ge_atTop (max 3 (a+2*k)),
    Metric.tendsto_nhds.mp hScaled ε hε] with n hIntN hn hError
  intro f hf
  obtain ⟨E⟩ := exists_spherical_allocation_of_large_cusps p E0 n (by omega)
  have hs : WP.Stable 0 n := by unfold WP.Stable; omega
  let q (y : PositiveLengths l) :=
    normalizedFunctional 0 a k (rootIntegralAt p F 0 a hr y R hR j hj f)*(∏ e, y.val e)
  let c (y : PositiveLengths l) := scaledSphereCapDensity G a n (L y)
  let d (y : PositiveLengths l) := criticalSphereCapDensity G a (L y)
  have hEq (y : PositiveLengths l) :
      literalExteriorKernel (n:=n) p F 0 0 a hr y R hR j hj f/(2*Real.pi*((n:ℝ)-2)) = q y*c y := by
    rw [actual_spherical_root_kernel_coefficient p E F hs hr y R hR j hj f]
    dsimp only [q,c,L,scaledSphereCapDensity,sourceRootLengths]
    ring
  have hMeas : Measurable q := (measurable_normalized_root_integral W0 S F hF p 0 a hr R hR j hj f).mul
    (Finset.measurable_prod _ (fun e _ => (measurable_pi_apply e).comp measurable_subtype_coe))
  have hNorm : ∀ᵐ y ∂μ, ‖q y‖ ≤ B := by
    filter_upwards [ae_restrict_mem (measurableSet_physicalBox l W)] with y hy
    simpa only [Real.norm_eq_abs,mul_one] using hRoot 0 a k hr p (by omega) f 1 zero_le_one hf y hy
  have hi₀ : Integrable (fun y => q y*c y) μ := hIntN.bdd_mul hMeas.aestronglyMeasurable hNorm
  have hi₁ : Integrable (fun y => q y*d y) μ := hCrit.bdd_mul hMeas.aestronglyMeasurable hNorm
  have hd : Integrable (fun y => |c y-d y|) μ := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hIntN.sub hCrit).norm
  change Integrable _ μ ∧ Integrable (fun y => q y*d y) μ ∧ _
  simp_rw [hEq]
  refine ⟨hi₀,hi₁,?_⟩
  rw [←integral_sub hi₀ hi₁]
  calc
    _ ≤ ∫ y, |q y*c y-q y*d y| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun y => q y*c y-q y*d y)
    _ ≤ ∫ y, B*|c y-d y| ∂μ := by
      apply integral_mono_ae (by simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hi₀.sub hi₁).norm)
        (hd.const_mul B)
      filter_upwards [hNorm] with y hy
      rw [←mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hy) (abs_nonneg _)
    _ ≤ ε := by
      rw [integral_const_mul]
      exact (le_abs_self _).trans (by simpa only [Real.dist_eq,sub_zero] using hError.le)

end WP.V5.Stage1.SphereLimit
