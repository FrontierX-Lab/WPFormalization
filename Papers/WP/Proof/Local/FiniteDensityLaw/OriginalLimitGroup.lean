import Papers.WP.Proof.Local.FiniteDensityLaw.Sequence
import Papers.WP.Proof.Local.ActualJointPrintedFamily.Zero
import Papers.WP.Proof.Local.CriticalModelLaw.RealFactorial
import Papers.WP.Proof.Local.SourceMeanScaling.Mean
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! The original Appendix T group reconstruction, with existence and uniqueness
on the same discrete torsion-free group law and the printed factorial means. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

universe v w z
open MeasureTheory Set Filter
open scoped Topology NNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Local.FiniteDensityLaw

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Local.Statements WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup
open WP.V5.Local.InvariantLaw WP.V5.Local.AreaRootedBalls WP.V5.Local.HyperbolicLaw
open WP.V5.Local.PrimitiveRecovery WP.V5.Local.SpatialInversion WP.V5.Local.WindowProbability
open WP.V5.RawFibre WP.V5.RootLength WP.V5.Stage1.NativeQuotient

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{0,v,w,z} G H) {hc : CompleteAmbient A}
  (SB : SourceBundle A hc) (W0 : ClassicalWPSource SB)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W0)

include MI in
/-- The actual primitive-window laws determine one random group. Its
complete measured quotient has the original fixed-radius WP limit, and
its factorial moments are the printed functional of the actual fibres. -/
theorem original_unique_wp_limit_group
    (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hLam : 0 < lam)
    (hd : Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam)) :
    let C := quotientClassicalGeometry
    let ρ (k : ℕ) := surfaceRootedWPLaw SB (gs k) (ns k) (hs k)
    ∃ F : FibreFamily G,
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((Slices.typeSource g n st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∃! η : Measure SurfaceGroup, IsProbabilityMeasure η ∧
        (∀ R : ℝ, Tendsto (fun k => totalVariationDistance
          ((ρ k).map (fun Γ => primitiveConfigurationExact Γ R))
          (η.map (fun Γ => primitiveConfigurationExact Γ R))) atTop (𝓝 0)) ∧
        (∀ N : ℕ, Tendsto (fun k => totalVariationDistance
          ((ρ k).map (fun Γ => actualFullWindow Γ N))
          (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0)) ∧
        (∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
          (wpBallLaw SB C (gs k) (ns k) (hs k) r)
          (ballLaw C (unframedQuotientLaw C η) r)) atTop (𝓝 0)) ∧
        (∀ R : ℝ, expectedFactorialMeasure (η.map (fun Γ => primitiveConfigurationExact Γ R)) 0 =
          Measure.dirac (fun i : Fin 0 => Fin.elim0 i)) ∧
        (∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
          (∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
            (η.map (fun Γ => primitiveConfigurationExact Γ R)) j) =
            fullPrintedLimitFunctional F lam R hR j hj f) := by
  intro C ρ
  obtain ⟨F,hRep,hMean⟩ := WP.V5.MeanScale.exists_actual_full_printed_mean_bounded_model.{v,w,z} W0 Slices
  have hpos (k : ℕ) : G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0 :=
    WP.V5.FiniteMean.actual_wp_mass_nonzero (gs k) (ns k) (hs k)
  let (k : ℕ) : IsProbabilityMeasure (ρ k) :=
    surfaceRootedWPLaw_isProbability SB (gs k) (ns k) (hs k) (hpos k)
  obtain ⟨η,hProb,_,hPrim,hFull,hBall⟩ :=
    actual_finite_density_group_limit SB W0 Slices T MI gs ns hs hpos hg lam hLam hd C
  let : IsProbabilityMeasure η := hProb
  refine ⟨F,hRep,η,⟨hProb,hPrim,hFull,?_,JointPrintedFamily.actual_zero_factorial_measure η,?_⟩,?_⟩
  · intro r
    rw [unframedQuotientLaw_ballLaw]
    exact hBall r
  · intro R hR j hj f
    have hlim : Tendsto (fun k => prelimitWindowIntegral SB (gs k) (ns k) (hs k) R j f.val)
        atTop (𝓝 (fullPrintedLimitFunctional F lam R hR j hj f)) := by
      obtain ⟨K,hK,hf⟩ := f.property.2
      apply Metric.tendsto_nhds.mpr
      intro eps heps
      obtain ⟨N,hN⟩ := hMean T MI gs ns hs hg lam hLam hd R hR j hj K hK
        (eps / 2) (by positivity)
      filter_upwards [eventually_ge_atTop N] with k hk
      simpa only [Real.dist_eq] using (hN k hk f hf).trans_lt (by linarith : eps / 2 < eps)
    apply CriticalModelLaw.actual_real_factorial_reference_eq ρ (fun _ => inferInstance)
      η R hR j (hPrim R) f
    simpa only [ρ, source_expected_factorial_eq_prelimit, prelimitWindowIntegral] using hlim
  · rintro ν ⟨hν,_,hνFull,_⟩
    let : IsProbabilityMeasure ν := hν
    exact actual_group_tv_limit_unique ρ ν η hνFull hFull

end WP.V5.Local.FiniteDensityLaw
