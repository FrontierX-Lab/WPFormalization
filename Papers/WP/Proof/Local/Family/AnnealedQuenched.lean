import Papers.WP.Proof.Local.ActualQuenchedSource.Quenched

/-! The original equations (20.1)--(20.2), with the complete ordinary
geometric/source context required by their actual proof.  This replaces the
historical thin B/W/C statement: its omitted topology, compatibility,
Mirzakhani integration and bordered-source inputs are now explicit.
Every statistical existence, uniqueness and concentration claim is proved. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open MeasureTheory
namespace WP.V5.Local.Family
open WP.V5.Local.Statements WP.V5.Local.Joint WP.V5.Local.WPSource WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.BorderedSource

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

/-- The same complete unframed law is annealed and quenched for every finite
positive density, and is unique among all annealed candidate laws.
The added arguments are the independent ordinary data of the actual proof,
not variance, convergence, or law-existence assumptions. -/
theorem annealed_quenched_local_family (B : SourceBundle A hcomplete)
    (W : ClassicalWPSource B) (C : QuotientClassicalGeometry)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W) :
    ∀ lam : ℝ, 0 < lam → ∃ L : Measure (HyperbolicClass C),
      AnnealedAt B C lam L ∧ QuenchedAt B C lam L ∧
      ∀ L' : Measure (HyperbolicClass C), AnnealedAt B C lam L' → L' = L := by
  intro lam hlam
  obtain ⟨eta, _hIRS, hA, _hMTP, hQ⟩ :=
    WP.V5.Local.ActualFullConcentration.exists_same_actual_irs_annealed_quenched
      A T AC B W MI S C lam hlam
  refine ⟨unframedQuotientLaw C eta, hA, hQ, ?_⟩
  intro L' hL'
  exact WP.V5.Local.HyperbolicLaw.annealedAt_at_most_one B C lam hlam.le
    L' (unframedQuotientLaw C eta) hL' hA

/-- Equation (20.1), with its original unframed law, quantifiers and
uniqueness, follows from the annealed construction alone. -/
theorem wp_local_tv (B : SourceBundle A hcomplete)
    (W : ClassicalWPSource B) (C : QuotientClassicalGeometry)
    (T : MulticurveTopology.{0,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W) :
    LocalTVTarget B C :=
  WP.V5.Local.FiniteDensityLaw.actual_localTVTarget B W S T MI C

/-- Equation (20.2) for the very same law as (20.1), all bounded Borel ball
tests, and every fixed finite radius, now proved from full actual hV. -/
theorem wp_local_quenched (B : SourceBundle A hcomplete)
    (W : ClassicalWPSource B) (C : QuotientClassicalGeometry)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W) :
    LocalQuenchedTarget B C := by
  intro lam hlam
  obtain ⟨L, hA, hQ, hU⟩ := annealed_quenched_local_family B W C T AC MI S lam hlam
  exact ⟨L, ⟨hA, hQ⟩, fun L' hL' => hU L' hL'.1⟩

end WP.V5.Local.Family
