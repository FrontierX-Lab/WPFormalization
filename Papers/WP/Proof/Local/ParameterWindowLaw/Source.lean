import Papers.WP.Proof.Local.ParameterWindowLaw.Plane

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped ENNReal Classical BigOperators Topology NNReal
namespace WP.V5.Local.ParameterLaw
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.SurfaceRooting
open WP.V5.Local.Statements WP.V5.Local.InvariantLaw WP.V5.Local.Factorial.TVProof WP.V5.RawFibre
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- The original annealed family is genuinely continuous in fixed-radius
TV, and tends to the actual plane quotient as positive density tends to zero.
No prelimit zero-density statement or second-moment hypothesis is inserted. -/
theorem exists_actual_continuous_plane_family (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) :
    ∃eta : PositiveDensity→Measure SurfaceGroup,
      (∀p : PositiveDensity,IsSurfaceIRS (eta p) ∧
        AnnealedAt SB C p.val (unframedQuotientLaw C (eta p))) ∧
      (∀p0 : PositiveDensity,∀r : ℝ≥0,Tendsto (fun p : PositiveDensity=>totalVariationDistance
        (ballLaw C (unframedQuotientLaw C (eta p)) r)
        (ballLaw C (unframedQuotientLaw C (eta p0)) r)) (𝓝 p0) (𝓝 0)) ∧
      ∀r : ℝ≥0,Tendsto (fun p : PositiveDensity=>totalVariationDistance
        (ballLaw C (unframedQuotientLaw C (eta p)) r)
        (ballLaw C (unframedQuotientLaw C (Measure.dirac planeGroup)) r))
        planeParameterFilter (𝓝 0) := by
  obtain ⟨L,_LI,eta,hData,hCont,hPlane,_hInf⟩:=exists_actual_parameter_family SB W0 S T MI C
  have hprob (p : PositiveDensity) : IsProbabilityMeasure (eta p):=(hData p).1.1
  let _ (p : PositiveDensity) : IsProbabilityMeasure (eta p):=hprob p
  refine ⟨eta,fun p=>⟨(hData p).1,(hData p).2.1⟩,?_,?_⟩
  · intro p0 r
    apply actual_ball_tv_of_primitive_tv C eta hprob (eta p0) (r:=r)
    intro N
    apply actual_primitive_tv_of_factorial_tv eta hprob (eta p0) N
    intro j hj
    exact actual_factorial_tv_of_uniform_reference eta hprob (eta p0) N j
      (fun p f=>L p.val (N:ℝ) (Nat.cast_nonneg N) j hj f)
      (fun f=>L p0.val (N:ℝ) (Nat.cast_nonneg N) j hj f)
      (fun p=>(hData p).2.2 N j hj) ((hData p0).2.2 N j hj) (hCont p0 N j hj)
  · intro r
    apply actual_ball_tv_of_primitive_tv C eta hprob (Measure.dirac planeGroup) (r:=r)
    intro N
    exact actual_plane_primitive_endpoint eta hprob N
      (fun j hj p f=>L p.val (N:ℝ) (Nat.cast_nonneg N) j hj f)
      (fun j hj p=>(hData p).2.2 N j hj) (fun j hj=>hPlane N j hj)

/-- Every family satisfying the ORIGINAL annealed predicate has these
same continuity/plane properties. Uniqueness transfers the actual construction;
there is no hidden restriction to candidates with a supplied framed lift. -/
theorem original_annealed_family_continuous_plane (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry)
    (laws : PositiveDensity→Measure (HyperbolicClass C))
    (hlaws : ∀p,AnnealedAt SB C p.val (laws p)) :
    (∀p0 : PositiveDensity,∀r : ℝ≥0,Tendsto (fun p : PositiveDensity=>totalVariationDistance
      (ballLaw C (laws p) r) (ballLaw C (laws p0) r)) (𝓝 p0) (𝓝 0)) ∧
    ∀r : ℝ≥0,Tendsto (fun p : PositiveDensity=>totalVariationDistance
      (ballLaw C (laws p) r)
      (ballLaw C (unframedQuotientLaw C (Measure.dirac planeGroup)) r))
      planeParameterFilter (𝓝 0) := by
  obtain ⟨eta,hData,hCont,hPlane⟩:=exists_actual_continuous_plane_family SB W0 S T MI C
  have heq (p : PositiveDensity) : laws p=unframedQuotientLaw C (eta p):=
    HyperbolicLaw.annealedAt_at_most_one SB C p.val p.property.le _ _ (hlaws p) (hData p).2
  simp_rw [heq]
  exact ⟨hCont,hPlane⟩

end WP.V5.Local.ParameterLaw
