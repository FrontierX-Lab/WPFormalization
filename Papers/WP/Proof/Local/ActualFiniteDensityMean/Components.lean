import Papers.WP.Proof.Local.ActualFiniteDensityMean.LimitBounds
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Source
import Papers.WP.Proof.Local.ParabolicMean.Uniform

/-! Physical-area normalization of the actual mean components. Intermediate
uniform hypotheses are discharged by the existing OWN producers in Total. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set Filter MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators Topology
namespace WP.V5.FiniteMean
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.AnnularMean WP.V5.Local.ParabolicMean WP.V5.Stage1.LeadingLimit WP.V5.Stage1.PositivePlanar
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}

/-- True same-source scaling. hMean is an internal consumer argument,
supplied from the actual all-pattern theorem in the final assembly. -/
theorem nonannular_area_mean_uniform (SB:SourceBundle A hc)
 (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))(hg:Tendsto gs atTop atTop)
 (lam:ℝ)(hlam:0<lam)(hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (R:ℝ)(hR:0≤R)(j:ℕ)(L:BorelWindowTest R j→ℝ)
 (hMean:∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
 |(∫X:G.Moduli (gs m) (ns m) (fun _=>0),WP.V5.OuterSigned.sourceSigned
   (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X) (SB.regularity (gs m) (ns m) (hs m) X)
   R j (extendWindowTest f.val) ∂wpProbability G (gs m) (ns m))/(ns m:ℝ)-L f|≤eps):
 ∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
 |(∫X:G.Moduli (gs m) (ns m) (fun _=>0),WP.V5.OuterSigned.sourceSigned
   (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X) (SB.regularity (gs m) (ns m) (hs m) X)
   R j (extendWindowTest f.val) ∂wpProbability G (gs m) (ns m))/physicalArea (gs m) (ns m)-
  (lam/(2*Real.pi*(2+lam)))*L f|≤eps:=by
 obtain ⟨C,hC,hBound⟩:=nonannular_limit_unit_bound SB gs ns hs hg lam hlam hd R hR j L hMean
 let fn:=fun (m:ℕ)(f:BorelWindowTest R j)=>
  (∫X:G.Moduli (gs m) (ns m) (fun _=>0),WP.V5.OuterSigned.sourceSigned
   (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X) (SB.regularity (gs m) (ns m) (hs m) X)
   R j (extendWindowTest f.val) ∂wpProbability G (gs m) (ns m))/(ns m:ℝ)
 have hu:=uniform_scalar_rescale (fun f:BorelWindowTest R j=>∀t,|f.val t|≤1) fn L hMean C hC hBound
  (fun m=>cuspCoefficient (gs m) (ns m)) (lam/(2*Real.pi*(2+lam)))
  (coefficient_tendsto_finite_density gs ns hs lam hlam.le hg hd)
 have hn:=cusps_tendsto_of_positive_density gs ns hg lam hlam hd
 obtain ⟨Nn,hNn⟩:=eventually_atTop.mp (hn.eventually_ge_atTop 1)
 intro eps heps
 obtain ⟨N,hN⟩:=hu eps heps
 refine ⟨max N Nn,?_⟩
 intro m hm f hf
 have h0:(ns m:ℝ)≠0:=by exact_mod_cast (show ns m≠0 by have:=hNn m ((le_max_right N Nn).trans hm);omega)
 have h:=hN m ((le_max_left N Nn).trans hm) f hf
 have he:cuspCoefficient (gs m) (ns m)*fn m f=
  (∫X:G.Moduli (gs m) (ns m) (fun _=>0),WP.V5.OuterSigned.sourceSigned
   (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X) (SB.regularity (gs m) (ns m) (hs m) X)
   R j (extendWindowTest f.val) ∂wpProbability G (gs m) (ns m))/physicalArea (gs m) (ns m):=by
    dsimp [cuspCoefficient,fn]
    field_simp [h0]
 rw [he] at h
 exact h

variable (SB:SourceBundle A hc)(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (T:MulticurveTopology.{0,v,w,z} G H)(MI:MirzakhaniIntegration G H T)
include W0 S T MI in
/-- Actual simple-waist component, including every original simple class,
normalized by the physical area. No weak simple_iff dictionary is assumed. -/
theorem simple_area_mean_uniform
 (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))(hg:Tendsto gs atTop atTop)
 (lam:ℝ)(hlam:0<lam)(hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
 ∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
 |(∫X:G.Moduli (gs m) (ns m) (fun _=>0),actualSimpleSum (A.model (gs m) (ns m) X) R (annularWeight R j f.val)
   ∂wpProbability G (gs m) (ns m))/physicalArea (gs m) (ns m)-
  (1/(2*Real.pi*(2+lam)))*(∫t in Icc 0 R,annularWeight R j f.val t*t*positivePlanarDensity P G lam t)|≤eps:=by
 let fn:=fun (m:ℕ)(f:BorelWindowTest R j)=>
  (∫X:G.Moduli (gs m) (ns m) (fun _=>0),actualSimpleSum (A.model (gs m) (ns m) X) R (annularWeight R j f.val)
   ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)
 let L:=fun f:BorelWindowTest R j=>∫t in Icc 0 R,annularWeight R j f.val t*t*positivePlanarDensity P G lam t
 have hMean:∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→|fn m f-L f|≤eps:=by
  intro eps heps
  obtain ⟨N,hN⟩:=actual_source_annular_mean_uniform A hc T MI W0 S gs ns hg lam hlam hd R hR j hj eps heps
  refine ⟨N,?_⟩
  intro m hm f hf
  have h:=(hN m hm f.val f.property.1 hf).2
  have he:(fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
    ∑'gamma:WP.V5.Stage1.PositiveTupleSplit.SimpleCurve (A.model (gs m) (ns m) X),
     WP.V5.Stage1.CyclicModels.hyperbolicSignedFibre ((A.model (gs m) (ns m) X).curves.length gamma.val)
      ((A.model (gs m) (ns m) X).curves.representative gamma.val).period_pos R j (extendWindowTest f.val))=
    (fun X=>actualSimpleSum (A.model (gs m) (ns m) X) R (annularWeight R j f.val)):=by
      funext X;exact source_annular_sum_eq _ R j hj f.val
  rw [he] at h
  exact h
 obtain ⟨C,hC,hBound⟩:=simple_limit_unit_bound (G:=G) gs ns hg lam hlam hd R hR j hj
 have hb:∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→|L f|≤C:=
  fun f hf=>(hBound f.val f.property.1 hf).2
 have hu:=uniform_scalar_rescale (fun f:BorelWindowTest R j=>∀t,|f.val t|≤1) fn L hMean C hC hb
  (fun m=>(gs m:ℝ)/physicalArea (gs m) (ns m)) (1/(2*Real.pi*(2+lam)))
  (genus_area_scale_tendsto gs ns hs hg lam hlam hd)
 obtain ⟨Ng,hNg⟩:=eventually_atTop.mp (hg.eventually_ge_atTop 1)
 intro eps heps
 obtain ⟨N,hN⟩:=hu eps heps
 refine ⟨max N Ng,?_⟩
 intro m hm f hf
 have h0:(gs m:ℝ)≠0:=by exact_mod_cast (show gs m≠0 by have:=hNg m ((le_max_right N Ng).trans hm);omega)
 have h:=hN m ((le_max_left N Ng).trans hm) f hf
 have he:((gs m:ℝ)/physicalArea (gs m) (ns m))*fn m f=
  (∫X:G.Moduli (gs m) (ns m) (fun _=>0),actualSimpleSum (A.model (gs m) (ns m) X) R (annularWeight R j f.val)
   ∂wpProbability G (gs m) (ns m))/physicalArea (gs m) (ns m):=by
    dsimp [fn]
    field_simp [h0]
 rw [he] at h
 exact h

end WP.V5.FiniteMean
