import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Integrability

/-! Actual own consumer under the exact narrow intrinsic proposition.
The intrinsic I_H depends on physical L only; density changes the literal
cap/root factors and the original prefactor, including a=0. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators Topology
universe u v w
namespace WP.V5.Stage1.NonsimpleFunctional
open WP WP.External WP.V5.Spectral Set Filter MeasureTheory
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B0 : WP.V5.Local.Joint.SourceBundle A hc}
  {W0 : WP.V5.Local.WPSource.ClassicalWPSource B0}
  {Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0}
  {N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M}
  (hreg : ClassicalIntrinsicFibreTarget W0 Slices M N)
include hreg

/-- Actual outer length integral is continuous at EVERY positive density,
by one genuine produced cap/Bessel bound and the physical unnormalized I_H. -/
theorem outerIntegral_continuousOn (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    ContinuousOn (fun lam : ℝ => ∫L : Fin k→ℝ,
      normalizedFibre M a k hs L f T*capWeight P G lam L) (Ioi (0 : ℝ)) := by
  intro lam hlam
  apply ContinuousAt.continuousWithinAt
  obtain ⟨C,hC,hcap⟩ := capWeight_box_bound P G k (2*T)
  have hdom := (normalizedFibre_integrable M hreg a k hs hk f T B hf).abs.const_mul C
  have hp : ∀ᶠnu in 𝓝 lam,0<nu := isOpen_Ioi.mem_nhds hlam
  apply tendsto_integral_filter_of_dominated_convergence
    (fun L : Fin k→ℝ => C*|normalizedFibre M a k hs L f T|)
  · filter_upwards [hp] with nu hnu
    exact ((normalizedFibre_measurable M hreg a k hs hk f T B hf).mul
      (capWeight_measurable P G nu hnu k)).aestronglyMeasurable
  · filter_upwards [hp] with nu hnu
    apply Eventually.of_forall
    intro L
    simp only [Real.norm_eq_abs,abs_mul]
    by_cases hL : L∈Icc (fun _=>0) (fun _=>2*T)
    · simpa only [mul_comm C] using
        mul_le_mul_of_nonneg_left (hcap nu hnu L hL) (abs_nonneg (normalizedFibre M a k hs L f T))
    · rw [normalizedFibre,rawFibre_zero_off_box M hreg a k hs hk f T B hf L hL,mul_zero,abs_zero,zero_mul,mul_zero]
  · exact hdom
  · exact Eventually.of_forall (fun L =>
      (continuousAt_const.mul ((capWeight_continuousOn P G L).continuousAt
        (isOpen_Ioi.mem_nhds hlam))).tendsto)

/-- Exact source factorial/power normalization, with no restriction a>=1
and no endpoint extension at zero or infinite density. -/
theorem typeFunctional_continuousOn (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    ContinuousOn (fun lam : ℝ => typeFunctional M a k hs lam f T) (Ioi (0 : ℝ)) := by
  unfold typeFunctional
  exact (prefactor_continuousOn a k).mul (outerIntegral_continuousOn M hreg a k hs hk f T B hf)

end WP.V5.Stage1.NonsimpleFunctional
