import Papers.WP.Proof.Local.SphereFamilyEndpoint.ActualFactorialSphere
import Papers.WP.Proof.Local.ParameterWindowLaw.TV
import Papers.WP.Proof.Local.SpatialFactorialInversion.SourceLaws

/-! The finite-sphere consequence of W.7 via the original factorial inversion
and W.1. The limit has the very same critical factorial functional. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe v w z
open Set Filter MeasureTheory
open scoped Topology UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Local.CriticalAllWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup
open WP.V5.Local.HyperbolicLaw WP.V5.Local.Statements WP.V5.Local.DoubleSurface
open WP.V5.Local.AreaRootedBalls WP.V5.Local.PrimitiveRecovery WP.V5.Local.FactorialGroup
open WP.V5.Local.SpatialInversion WP.V5.Local.InvariantLaw WP.V5.RawFibre

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
  (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)

include MI in
/-- The actual finite WP spheres converge in window TV and measured-ball TV
to the critical law produced by the same parameter construction. This is
the first TV consequence after Proposition W.7. -/
theorem exists_actual_sphere_ball_tv_w7 (C : QuotientClassicalGeometry) :
    ∃ F : FibreFamily G,
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f ((S.typeSource g n st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∃ theta : Measure SurfaceGroup, IsProbabilityMeasure theta ∧
      (∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
        (∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
          (theta.map (fun Γ => primitiveConfigurationExact Γ R)) j) =
          SphereFamily.criticalTotalFunctional F R hR j hj f) ∧
      ∀ (ns : ℕ → ℕ) (hs : ∀ i, WP.Stable 0 (ns i+1)), Tendsto ns atTop atTop →
        (∀ (N j : ℕ), Tendsto (fun i => totalVariationDistance
          (prelimitFactorialMeasure SB 0 (ns i+1) (hs i) N j)
          (expectedFactorialMeasure (theta.map (fun Γ => primitiveConfigurationExact Γ N)) j)) atTop (𝓝 0)) ∧
        (∀ (N : ℕ), Tendsto (fun i => totalVariationDistance
          ((surfaceRootedWPLaw SB 0 (ns i+1) (hs i)).map (fun Γ => primitiveConfigurationExact Γ N))
          (theta.map (fun Γ => primitiveConfigurationExact Γ N))) atTop (𝓝 0)) ∧
        ∀ r : ℝ≥0, Tendsto (fun i => totalVariationDistance (wpBallLaw SB C 0 (ns i+1) (hs i) r)
          (ballLaw C (unframedQuotientLaw C theta) r)) atTop (𝓝 0) := by
  obtain ⟨F,hRep,_eta,theta,hTheta,_hData,hCritical,hZero,hZeroS,_hParam,_hSphere⟩ :=
    exists_actual_genus_zero_factorial_limits_w7 A T AC SB W0 MI S C
  let _ : IsProbabilityMeasure theta := hTheta
  refine ⟨F,hRep,theta,hTheta,hCritical,?_⟩
  intro ns hs hn
  let rho (i : ℕ) := surfaceRootedWPLaw SB 0 (ns i+1) (hs i)
  have hP (i : ℕ) : IsProbabilityMeasure (rho i) :=
    surfaceRootedWPLaw_isProbability SB 0 (ns i+1) (hs i) (WP.V5.FiniteMean.actual_wp_mass_nonzero 0 (ns i+1) (hs i))
  have hA (N j : ℕ) (hj : 0 < j) : Tendsto (fun i => totalVariationDistance
      (expectedFactorialMeasure ((rho i).map (fun Γ => primitiveConfigurationExact Γ N)) j)
      (expectedFactorialMeasure (theta.map (fun Γ => primitiveConfigurationExact Γ N)) j)) atTop (𝓝 0) := by
    let hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
    apply ParameterLaw.actual_factorial_tv_of_uniform_reference rho hP theta N j
      (fun i f => prelimitWindowIntegral SB 0 (ns i+1) (hs i) N j f.val)
      (SphereFamily.criticalTotalFunctional F N hN j hj)
    · intro i f _
      dsimp [rho]
      rw [source_expected_factorial_eq_prelimit]
      rfl
    · intro f _
      exact hCritical N hN j hj f
    · intro ε he
      exact (hn.eventually (SphereFamily.actual_sphere_prelimit_factorial_uniform_w7
        W0 S T AC MI F hRep N hN j hj ε he)).mono (fun i hi => hi (hs i))
  have hQ (N : ℕ) := ParameterLaw.actual_primitive_tv_of_factorial_tv rho hP theta N (hA N)
  refine ⟨?_,hQ,?_⟩
  · intro N j
    by_cases hj : 0 < j
    · simpa only [rho,source_expected_factorial_eq_prelimit] using hA N j hj
    · have h0 : j=0 := by omega
      subst j
      let d : Measure (Fin 0 → PSL2) := Measure.dirac (fun i : Fin 0 => Fin.elim0 i)
      have hd : totalVariationDistance d d = 0 := le_antisymm
        (WP.V5.Local.Factorial.TVProof.totalVariationDistance_le d d 0 (fun _ _ => by simp))
        (WP.V5.Local.Factorial.TVProof.totalVariationDistance_nonneg d d)
      have hL (i : ℕ) := hZeroS (ns i) (hs i) N
      have hR := (hZero (N:ℝ)).2
      simp only [hL,hR,← show d=Measure.dirac (fun i : Fin 0 => Fin.elim0 i) from rfl,hd]
      exact tendsto_const_nhds
  · intro r
    simpa only [rho,wpBallLaw_eq_rooted_surface_pushforward,unframedQuotientLaw_ballLaw] using
      ParameterLaw.actual_ball_tv_of_primitive_tv C rho hP theta hQ r

end WP.V5.Local.CriticalAllWindows
