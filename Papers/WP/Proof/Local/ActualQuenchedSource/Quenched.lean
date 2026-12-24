import Papers.WP.Proof.Local.ActualQuenchedSource.Concentration
import Papers.WP.Proof.Local.ActualFactorialConcentration.Quenched

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal NNReal
namespace WP.V5.Local.ActualFullConcentration
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.Factorial WP.V5.Local.SpatialInversion
open WP.V5.Local.ParabolicMean WP.V5.Local.AnnularVariance WP.V5.FiniteMean
open WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Local.BorderedSource WP.V5.Local.InvariantLaw WP.V5.Local.HyperbolicLaw
open WP.V5.Local.DoubleSurface
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}(A:AmbientRealization H)
 (T:MulticurveTopology.{0,v,w,z} G H)(AC:AmbientCurveCompatibility A T)
 (SB:SourceBundle A AC.complete_domain)(W0:ClassicalWPSource SB)
 (MI:MirzakhaniIntegration G H T)(S:ClassicalBorderedSlices W0)


open WP.V5.Local.FactorialConcentration
include W0 MI S in
/-- Full original factorial variance, with no remaining nonannular variance premise. -/
theorem actual_factorial_hV
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
:
    ∀N:ℕ,0<N→∀j:ℕ,1≤j→∀f:WindowTuple (N:ℝ) j→ℝ,
      Measurable f→(∃K:ℝ,∀a,‖f a‖≤K)→
      Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
        (conditionalFactorialStatistic SB (gs m) (ns m) (hs m) N j f X-
          ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
            conditionalFactorialStatistic SB (gs m) (ns m) (hs m) N j f Z
            ∂wpProbability G (gs m) (ns m))^2
        ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)) := by
  apply actual_factorial_hV_of_nonannular A T AC SB W0 MI gs ns hs hg lam hlam hd _
  intro N hN j hj f hf K hK hb
  exact actual_nonannular_raw_centered_l2 SB W0 S T gs ns hs hg lam hlam hd
    (N:ℝ) (by positivity) j (by omega) f hf K hK hb

include W0 MI S in
/-- Full original factorial variance, with no remaining nonannular variance premise. -/
theorem actual_same_annealed_quenched
    (C:QuotientClassicalGeometry)(L:Measure (HyperbolicClass C))
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (hAnnealed:AnnealedAt SB C lam L)
    (r:ℝ≥0)(F:CompactGHP→ℝ)(hF:Measurable F)(hb:∃K:ℝ,∀b,|F b|≤K):
    (∀m,MemLp (fun X=>spatialAverage SB C (gs m) (ns m) (hs m) X r F-
      ∫s,F (hyperbolicBall C s r) ∂L) 2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X,
      (spatialAverage SB C (gs m) (ns m) (hs m) X r F-
        ∫s,F (hyperbolicBall C s r) ∂L)^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)) := by
  apply source_same_annealed_quenched_of_nonannular A T AC SB W0 MI C L gs ns hs hg lam hlam hd hAnnealed _ r F hF hb
  intro N hN j hj f hf K hK hb
  exact actual_nonannular_raw_centered_l2 SB W0 S T gs ns hs hg lam hlam hd
    (N:ℝ) (by positivity) j (by omega) f hf K hK hb

include W0 MI S in
/-- ONE actual IRS and its SAME annealed, unimodular and quenched law before all sequences/tests. -/
theorem exists_same_actual_irs_annealed_quenched
    (C:QuotientClassicalGeometry)(lam:ℝ)(hlam:0<lam):
    ∃eta:Measure SurfaceGroup,IsSurfaceIRS eta ∧
      AnnealedAt SB C lam (unframedQuotientLaw C eta) ∧
      IsUnimodularHyperbolicLaw C (unframedQuotientLaw C eta) ∧
      QuenchedAt SB C lam (unframedQuotientLaw C eta) := by
  obtain ⟨eta,hIRS,hAnnealed,hMTP⟩:=
    WP.V5.Local.FiniteDensityLaw.exists_actual_irs_annealed_unimodular SB W0 S T MI C lam hlam
  refine ⟨eta,hIRS,hAnnealed,hMTP,?_⟩
  intro gs ns hs _hpos hg hd r f hf hb
  exact actual_same_annealed_quenched A T AC SB W0 MI S C
    (unframedQuotientLaw C eta) gs ns hs hg lam hlam hd hAnnealed r f hf hb

include W0 MI S in
/-- The original unique-law quenched target for every finite positive cusp density. -/
theorem actual_local_quenched_target (C:QuotientClassicalGeometry):LocalQuenchedTarget SB C := by
  intro lam hlam
  obtain ⟨eta,_hIRS,hA,_hMTP,hQ⟩:=
    exists_same_actual_irs_annealed_quenched A T AC SB W0 MI S C lam hlam
  refine ⟨unframedQuotientLaw C eta,⟨hA,hQ⟩,?_⟩
  intro L hL
  exact WP.V5.Local.HyperbolicLaw.annealedAt_at_most_one SB C lam hlam.le
    L (unframedQuotientLaw C eta) hL.1 hA

end WP.V5.Local.ActualFullConcentration
