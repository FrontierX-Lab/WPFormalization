import Papers.WP.Proof.Local.HyperbolicLawReconstruction.Uniqueness
import Papers.WP.Proof.Local.HyperbolicLawReconstruction.DensitySequence
import Papers.WP.Proof.Local.FullWindowProjective.TVLimits

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe v w
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace WP.V5.Local.HyperbolicLaw
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.MeasuredGeometry
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

/-- ANY two original annealed candidates agree. This is unframed-law
uniqueness, not uniqueness only among limits with a chosen framed lift.
A genuine positive-mass stable WP sequence is constructed internally. -/
theorem annealedAt_at_most_one (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ ν : Measure (HyperbolicClass C))
    (hμ : AnnealedAt B C lam μ) (hν : AnnealedAt B C lam ν) : μ=ν := by
  let _ : IsProbabilityMeasure μ := hμ.1
  let _ : IsProbabilityMeasure ν := hν.1
  obtain ⟨g,n,hs,hpos,hg,hd⟩ := exists_positive_wp_density_sequence P G lam hlam
  apply finite_law_eq_of_integer_ball_laws C μ ν
  intro N
  let _ : IsProbabilityMeasure (ballLaw C μ (N : ℝ≥0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_hyperbolicBall C N).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (ballLaw C ν (N : ℝ≥0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_hyperbolicBall C N).aemeasurable).mpr inferInstance
  let _ (k : ℕ) : IsProbabilityMeasure (wpBallLaw B C (g k) (n k) (hs k) (N : ℝ≥0)) :=
    wpBallLaw_isProbability B C (g k) (n k) (hs k) N (hpos k)
  exact WindowProjective.event_tv_limit_unique
    (fun k => wpBallLaw B C (g k) (n k) (hs k) (N : ℝ≥0)) _ _
    (hμ.2 g n hs hpos hg hd N) (hν.2 g n hs hpos hg hd N)

/-- The original unique-existence quantifier adds no missing uniqueness
obligation once actual annealed existence has been proved. Existence itself
is explicitly not supplied by this reduction. -/
theorem existsUnique_annealed_of_exists (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (h : ∃ μ : Measure (HyperbolicClass C), AnnealedAt B C lam μ) :
    ∃! μ : Measure (HyperbolicClass C), AnnealedAt B C lam μ := by
  obtain ⟨μ,hμ⟩ := h
  exact ⟨μ,hμ,fun ν hν => annealedAt_at_most_one B C lam hlam ν μ hν hμ⟩

/-- The SAME law carries both original equations; uniqueness uses the
annealed clause, with no new variance or statistical hypothesis field. -/
theorem existsUnique_annealed_quenched_of_exists (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (lam : ℝ) (hlam : 0 ≤ lam)
    (h : ∃ μ : Measure (HyperbolicClass C), AnnealedAt B C lam μ ∧ QuenchedAt B C lam μ) :
    ∃! μ : Measure (HyperbolicClass C), AnnealedAt B C lam μ ∧ QuenchedAt B C lam μ := by
  obtain ⟨μ,hμ⟩ := h
  exact ⟨μ,hμ,fun ν hν => annealedAt_at_most_one B C lam hlam ν μ hν.1 hμ.1⟩

end WP.V5.Local.HyperbolicLaw
