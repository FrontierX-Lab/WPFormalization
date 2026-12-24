import Papers.WP.Proof.Local.ActualFactorialConcentration.Centered
import Papers.WP.Proof.Local.SpatialFactorialInversion.Quenched
import Papers.WP.Proof.Local.FiniteDensityLaw.Unimodularity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal NNReal
namespace WP.V5.Local.FactorialConcentration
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
 (MI:MirzakhaniIntegration G H T)

include W0 MI in
/-- Exact callback required by the original finite spatial inversion.
The explicit input remains the paper-OWN nonannular variance statement,
not an external assumption or an asserted full source variance. -/
theorem actual_factorial_hV_of_nonannular
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (hNon:∀(N:ℕ),0<N→∀(j:ℕ),1≤j→
      ∀(f:WindowTuple (N:ℝ) j→ℝ),Measurable f→∀(K:ℝ),0≤K→(∀a,‖f a‖≤K)→
      (∀ᶠm:ℕ in atTop,MemLp
        (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
          originalNonannularStatistic SB (hs m) X (N:ℝ) j f)
        2 (wpProbability G (gs m) (ns m))) ∧
      Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
        (originalNonannularStatistic SB (hs m) X (N:ℝ) j f-
          ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
            originalNonannularStatistic SB (hs m) Z (N:ℝ) j f
            ∂wpProbability G (gs m) (ns m))^2
        ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ))):
    ∀N:ℕ,0<N→∀j:ℕ,1≤j→∀f:WindowTuple (N:ℝ) j→ℝ,
      Measurable f→(∃K:ℝ,∀a,‖f a‖≤K)→
      Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
        (conditionalFactorialStatistic SB (gs m) (ns m) (hs m) N j f X-
          ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
            conditionalFactorialStatistic SB (gs m) (ns m) (hs m) N j f Z
            ∂wpProbability G (gs m) (ns m))^2
        ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)) := by
  intro N hN j hj f hf hb
  obtain ⟨K,hK⟩:=hb
  have hbound : ∀a,‖f a‖≤|K|:=fun a=>(hK a).trans (le_abs_self K)
  obtain ⟨hMem,hLim⟩:=hNon N hN j hj f hf |K| (abs_nonneg K) hbound
  exact (actual_factorial_concentration_of_nonannular A T AC SB W0 MI gs ns hs hg
    lam hlam hd N j (by omega) f hf |K| (abs_nonneg K) hbound hMem hLim).2

include W0 MI in
/-- The same original annealed law supplies the centering measure. Nothing
is re-chosen from factorial means. The sole outstanding paper-OWN premise
is stated on the actual nonannular statistic, and is to be discharged by
the independent two-root proof before a full quenched source is claimed. -/
theorem source_same_annealed_quenched_of_nonannular
    (C:QuotientClassicalGeometry)(L:Measure (HyperbolicClass C))
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (hAnnealed:AnnealedAt SB C lam L)
    (hNon:∀(N:ℕ),0<N→∀(j:ℕ),1≤j→
      ∀(f:WindowTuple (N:ℝ) j→ℝ),Measurable f→∀(K:ℝ),0≤K→(∀a,‖f a‖≤K)→
      (∀ᶠm:ℕ in atTop,MemLp
        (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
          originalNonannularStatistic SB (hs m) X (N:ℝ) j f)
        2 (wpProbability G (gs m) (ns m))) ∧
      Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
        (originalNonannularStatistic SB (hs m) X (N:ℝ) j f-
          ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
            originalNonannularStatistic SB (hs m) Z (N:ℝ) j f
            ∂wpProbability G (gs m) (ns m))^2
        ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)))
    (r:ℝ≥0)(F:CompactGHP→ℝ)(hF:Measurable F)(hb:∃K:ℝ,∀b,|F b|≤K):
    (∀m,MemLp (fun X=>spatialAverage SB C (gs m) (ns m) (hs m) X r F-
      ∫s,F (hyperbolicBall C s r) ∂L) 2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X,
      (spatialAverage SB C (gs m) (ns m) (hs m) X r F-
        ∫s,F (hyperbolicBall C s r) ∂L)^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)) := by
  let _ : IsProbabilityMeasure L := hAnnealed.1
  let nu:=ballLaw C L r
  let _ : IsProbabilityMeasure nu :=
    (Measure.isProbabilityMeasure_map_iff (measurable_hyperbolicBall C r).aemeasurable).mpr inferInstance
  have hpos : ∀m,G.wpMeasure (gs m) (ns m) (fun _=>0) univ≠0 :=
    fun m=>actual_wp_mass_nonzero (G:=G) (gs m) (ns m) (hs m)
  have hV:=actual_factorial_hV_of_nonannular A T AC SB W0 MI gs ns hs hg lam hlam hd hNon
  have htv:=hAnnealed.2 gs ns hs hpos hg hd r
  have h:=source_quenched_l2_of_factorial_concentration SB C gs ns hs hpos hV r nu htv F hF hb
  have he : (∫b,F b ∂nu)=(∫s,F (hyperbolicBall C s r) ∂L) :=
    integral_map_of_stronglyMeasurable (measurable_hyperbolicBall C r) hF.stronglyMeasurable
  simpa only [he] using h

include W0 MI in
/-- Choose the SAME genuine annealed IRS ONCE, before every sequence and
test. Its conditional quenched handoff uses the exact original nonannular
variance, still explicitly unproved here. This is not a claimed inhabitant
of LocalQuenchedTarget. The independent nonannular proof will discharge the
sole statistical implication premise in the final source assembly. -/
theorem exists_same_actual_irs_annealed_with_quenched_handoff
    (S:ClassicalBorderedSlices W0)(C:QuotientClassicalGeometry)(lam:ℝ)(hlam:0<lam):
    ∃eta:Measure SurfaceGroup,IsSurfaceIRS eta ∧
      AnnealedAt SB C lam (unframedQuotientLaw C eta) ∧
      IsUnimodularHyperbolicLaw C (unframedQuotientLaw C eta) ∧
      ∀(gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m)),
      Tendsto gs atTop atTop→
      Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)→
      (∀(N:ℕ),0<N→∀(j:ℕ),1≤j→
        ∀(f:WindowTuple (N:ℝ) j→ℝ),Measurable f→∀(K:ℝ),0≤K→(∀a,‖f a‖≤K)→
        (∀ᶠm:ℕ in atTop,MemLp
          (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
            originalNonannularStatistic SB (hs m) X (N:ℝ) j f)
          2 (wpProbability G (gs m) (ns m))) ∧
        Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
          (originalNonannularStatistic SB (hs m) X (N:ℝ) j f-
            ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
              originalNonannularStatistic SB (hs m) Z (N:ℝ) j f
              ∂wpProbability G (gs m) (ns m))^2
          ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)))→
      ∀(r:ℝ≥0)(F:CompactGHP→ℝ),Measurable F→(∃K:ℝ,∀b,|F b|≤K)→
      (∀m,MemLp (fun X=>spatialAverage SB C (gs m) (ns m) (hs m) X r F-
        ∫s,F (hyperbolicBall C s r) ∂unframedQuotientLaw C eta)
        2 (wpProbability G (gs m) (ns m))) ∧
      Tendsto (fun m=>∫X,
        (spatialAverage SB C (gs m) (ns m) (hs m) X r F-
          ∫s,F (hyperbolicBall C s r) ∂unframedQuotientLaw C eta)^2
        ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)) := by
  obtain ⟨eta,hIRS,hAnnealed,hMTP⟩:=
    WP.V5.Local.FiniteDensityLaw.exists_actual_irs_annealed_unimodular SB W0 S T MI C lam hlam
  refine ⟨eta,hIRS,hAnnealed,hMTP,?_⟩
  intro gs ns hs hg hd hNon r F hF hb
  exact source_same_annealed_quenched_of_nonannular A T AC SB W0 MI C
    (unframedQuotientLaw C eta) gs ns hs hg lam hlam hd hAnnealed hNon r F hF hb

end WP.V5.Local.FactorialConcentration
