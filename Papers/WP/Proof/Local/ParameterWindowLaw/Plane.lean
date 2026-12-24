import Papers.WP.Proof.Local.ParameterWindowLaw.TV

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped ENNReal Classical BigOperators Topology NNReal
namespace WP.V5.Local.ParameterLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial.ExpectedProof WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.Factorial.TVProof WP.V5.Local.PrimitiveRecovery WP.V5.Local.FactorialGroup
open WP.V5.Local.Statements WP.V5.Local.InvariantLaw WP.V5.RawFibre

/-- The ACTUAL identity PSL subgroup. Its quotient is the hyperbolic plane;
this is not an artificial carrier for the approximating source surfaces. -/
def planeGroup : SurfaceGroup := by
  let c : ClosedSubgroup PSL2 := {
    toSubgroup := (⊥ : Subgroup PSL2)
    isClosed' := by
      change IsClosed ((⊥ : Subgroup PSL2) : Set PSL2)
      have he : ((⊥ : Subgroup PSL2) : Set PSL2)={(1 : PSL2)} := by
        ext a
        exact Subgroup.mem_bot
      rw [he]
      exact isClosed_singleton
  }
  let q : SubgroupState := ⟨c⟩
  refine ⟨q,?_,?_⟩
  · change DiscreteTopology (⊥ : Subgroup PSL2)
    infer_instance
  · change TorsionFree (⊥ : Subgroup PSL2)
    intro a _m _hm _ha
    exact Subsingleton.elim a 1

theorem plane_primitive_configuration (R : ℝ) :
    primitiveConfigurationExact planeGroup R=emptyConfiguration := by
  have he : (primitiveConfigurationExact planeGroup R).atoms=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hp:=(mem_primitiveConfigurationExact planeGroup R a).mp ha
    have hm : a∈(⊥ : Subgroup PSL2):=hp.1.1
    exact hp.1.2.1 (Subgroup.mem_bot.mp hm)
  exact congrArg Configuration.mk he

/-- The identity group has no positive-order factorial atoms, for EVERY
radius; zero order retains its already proved Dirac identity. -/
theorem plane_expected_factorial_zero (R : ℝ) (j : ℕ) (hj : 0<j) :
    expectedFactorialMeasure ((Measure.dirac planeGroup).map
      (fun Gamma=>primitiveConfigurationExact Gamma R)) j=0 := by
  rw [Measure.map_dirac' (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact R),
    plane_primitive_configuration,expectedFactorialMeasure,
    Measure.dirac_bind (ExpectedProof.measurable_orderedFactorialMeasure j)]
  apply Measure.measure_univ_eq_zero.mp
  rw [orderedFactorialMeasure_univ]
  change ((0:ℕ).descFactorial j : ℝ≥0∞)=0
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj,Nat.cast_zero]

/-- A proved uniform zero scalar endpoint forces actual primitive-process
TV convergence to the ACTUAL plane group, through finite inversion. -/
theorem actual_plane_primitive_endpoint {iota : Type*} {l : Filter iota}
    (eta : iota→Measure SurfaceGroup) (heta : ∀i,IsProbabilityMeasure (eta i)) (N : ℕ)
    (L : ∀j : ℕ,0<j→iota→BorelWindowTest (N:ℝ) j→ℝ)
    (hL : ∀(j : ℕ)(hj : 0<j)(i : iota)(f : BorelWindowTest (N:ℝ) j),(∀a,|f.val a|≤1)→
      (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
        ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=L j hj i f)
    (hZero : ∀(j : ℕ)(hj : 0<j),∀eps : ℝ,0<eps→∀ᶠi in l,
      ∀f : BorelWindowTest (N:ℝ) j,(∀a,|f.val a|≤1)→|L j hj i f|<eps) :
    Tendsto (fun i=>totalVariationDistance
      ((eta i).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))
      ((Measure.dirac planeGroup).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))))
      l (𝓝 0) := by
  apply actual_primitive_tv_of_factorial_tv eta heta (Measure.dirac planeGroup) N
  intro j hj
  apply actual_factorial_tv_of_uniform_reference eta heta (Measure.dirac planeGroup) N j
    (L j hj) (fun _=>0) (hL j hj)
  · intro f _hf
    rw [plane_expected_factorial_zero (N:ℝ) j hj,integral_zero_measure]
  · intro eps heps
    filter_upwards [hZero j hj eps heps] with i hi
    intro f hf
    simpa only [sub_zero] using (hi f hf).le

end WP.V5.Local.ParameterLaw
