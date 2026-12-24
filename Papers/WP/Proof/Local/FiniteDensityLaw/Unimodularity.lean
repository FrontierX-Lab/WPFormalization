import Papers.WP.Proof.Local.FiniteDensityLaw.Annealed
import Papers.WP.Proof.Local.MarkedQuotientMassTransport.Unframed

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Statements WP.V5.Local.InvariantLaw WP.V5.Local.HyperbolicLaw
open WP.V5.Local.DoubleSurface
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- The SAME actual IRS, annealed limit and ALL original Borel double-class
mass-transport tests. The ordinary raw-frame/marked-class theorems are the
already reviewed exact ones; no statistical estimate is an incoming premise. -/
theorem exists_actual_irs_annealed_unimodular (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) (lam : ℝ) (hlam : 0<lam) :
    ∃eta : Measure SurfaceGroup,IsSurfaceIRS eta ∧
      AnnealedAt SB C lam (unframedQuotientLaw C eta) ∧
      IsUnimodularHyperbolicLaw C (unframedQuotientLaw C eta) := by
  obtain ⟨eta,heta,h⟩:=exists_actual_irs_annealed SB W0 S T MI C lam hlam
  exact ⟨eta,heta,h,MarkedQuotientMTP.actual_surfaceIRS_unframed_unimodular C eta heta⟩

/-- Any original annealed candidate is this SAME unimodular law. No framed
inverse or full-conjugacy converse for unoriented quotient classes is used. -/
theorem actual_annealed_law_unimodular (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) (lam : ℝ) (hlam : 0<lam)
    (mu : Measure (HyperbolicClass C)) (hmu : AnnealedAt SB C lam mu) :
    IsUnimodularHyperbolicLaw C mu := by
  obtain ⟨eta,_,h,hMTP⟩:=exists_actual_irs_annealed_unimodular SB W0 S T MI C lam hlam
  have heq:=annealedAt_at_most_one SB C lam hlam.le mu (unframedQuotientLaw C eta) hmu h
  rw [heq]
  exact hMTP

/-- Full unique existence with the same original annealed and unimodularity
clauses; the separate original quenched L² target is not part of this theorem. -/
theorem existsUnique_actual_annealed_unimodular (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) (lam : ℝ) (hlam : 0<lam) :
    ∃!mu : Measure (HyperbolicClass C),AnnealedAt SB C lam mu ∧
      IsUnimodularHyperbolicLaw C mu := by
  obtain ⟨mu,hmu,hunique⟩:=actual_localTVTarget SB W0 S T MI C lam hlam
  exact ⟨mu,⟨hmu,actual_annealed_law_unimodular SB W0 S T MI C lam hlam mu hmu⟩,
    fun nu hnu=>hunique nu hnu.1⟩

end WP.V5.Local.FiniteDensityLaw
