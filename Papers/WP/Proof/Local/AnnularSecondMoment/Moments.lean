import Papers.WP.Proof.Local.AnnularSecondMoment.Catalogue
import Papers.WP.Proof.Geometry.SimpleTruncatedMoments.Centering
import Papers.WP.Proof.Local.ActualFiniteDensityMean.Rescale

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.AnnularVariance
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.AnnularMean WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.SimpleTruncatedMoments
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral WP.V5.Local.ParabolicMean
open WP.V5.Stage1.PositivePlanar
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}(A:AmbientRealization H)
 (T:MulticurveTopology.{0,v,w,z} G H)(AC:AmbientCurveCompatibility A T)
 (B:SourceBundle A AC.complete_domain)(MI:MirzakhaniIntegration G H T)

/-- The actual finite unoriented catalogue, with both primitive orientations
already inside its original cyclic U weight. -/
def annularStatistic {g n:ℕ}(X:G.Moduli g n (fun _=>0))
    (R:ℝ)(j:ℕ)(f:WindowTuple R j→ℝ):ℝ:=
  actualSimpleSum (A.model g n X) R (annularWeight R j f)

/-- Physical-area normalization, never a genus/count proxy. -/
def annularAreaStatistic {g n:ℕ}(X:G.Moduli g n (fun _=>0))
    (R:ℝ)(j:ℕ)(f:WindowTuple R j→ℝ):ℝ:=
  annularStatistic A X R j f/physicalArea g n

def annularLimit (lam R:ℝ)(j:ℕ)(f:WindowTuple R j→ℝ):ℝ:=
  (1/(2*Real.pi*(2+lam)))*(∫t in Icc (0:ℝ) R,annularWeight R j f t*t*positivePlanarDensity P G lam t)

include AC MI in
/-- Actual first mean on the genuine complete catalogue, for every bounded
Borel U test; used together with the independent second moment. -/
theorem actual_annular_first_mean (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)(hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
    (C:ℝ)(hC:∀t,|f t|≤C):
    Tendsto (fun m=>(∫X:G.Moduli (gs m) (ns m) (fun _=>0),annularStatistic A X R j f
      ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)) atTop
      (𝓝 (∫t in Icc (0:ℝ) R,annularWeight R j f t*t*positivePlanarDensity P G lam t)):=by
  obtain ⟨K,_hK,hq,hb⟩:=actual_annular_weight_bounded R j hj f hf C hC
  have ht:=all_simple_weighted_first_mean H T MI gs ns hg lam hlam hd R hR
    (annularWeight R j f) hq K (fun t _=>hb t)
  simpa only [annularStatistic,actual_simple_sum_eq A T AC] using ht

include AC B MI in
/-- The genuine COMPLETE second moment, including diagonal, both leading
simple cuts, all other disjoint cuts and intersecting pairs. The true U
weight is bounded at zero length, so the old full bounded-test theorem
applies directly; no logarithmic orbital weight is substituted. -/
theorem actual_annular_second_mean (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)(hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
    (C:ℝ)(hC:∀t,|f t|≤C):
    Tendsto (fun m=>(∫X:G.Moduli (gs m) (ns m) (fun _=>0),(annularStatistic A X R j f)^2
      ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)^2) atTop
      (𝓝 ((∫t in Icc (0:ℝ) R,annularWeight R j f t*t*positivePlanarDensity P G lam t)^2)):=by
  obtain ⟨K,_hK,hq,hb⟩:=actual_annular_weight_bounded R j hj f hf C hC
  have ht:=simple_second_moment_limit H T A AC B MI gs ns hg lam hlam hd R hR
    (annularWeight R j f) hq K (fun t _=>hb t)
  simpa only [annularStatistic,actual_simple_sum_eq A T AC] using ht

include AC B MI in
/-- All required first/squared integrability and actual L2 membership are
proved on the same source probability before any centered integral. -/
theorem actual_annular_eventual_integrability (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)(hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
    (C:ℝ)(hC:∀t,|f t|≤C):
    ∀ᶠm:ℕ in atTop,
      Integrable (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>annularAreaStatistic A X R j f)
        (wpProbability G (gs m) (ns m)) ∧
      Integrable (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>(annularAreaStatistic A X R j f)^2)
        (wpProbability G (gs m) (ns m)) ∧
      MemLp (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>annularAreaStatistic A X R j f)
        2 (wpProbability G (gs m) (ns m)):=by
  obtain ⟨K,_hK,hq,hb⟩:=actual_annular_weight_bounded R j hj f hf C hC
  obtain ⟨N,hN⟩:=simpleSum_integrable_and_mean H T MI
  filter_upwards [hg.eventually_ge_atTop N,
    square_eventually_integrable_and_mean H T A AC B MI gs ns hg lam hlam hd R hR
      (annularWeight R j f) hq K (fun t _=>hb t)] with m hm hsq
  have h1:Integrable (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>annularAreaStatistic A X R j f)
      (wpProbability G (gs m) (ns m)):=by
    simpa only [annularAreaStatistic,annularStatistic,actual_simple_sum_eq A T AC] using
      ((hN (gs m) hm (ns m) R hR (annularWeight R j f) hq K (fun t _=>hb t)).1.div_const
        (physicalArea (gs m) (ns m)))
  have h2:Integrable (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>(annularAreaStatistic A X R j f)^2)
      (wpProbability G (gs m) (ns m)):=by
    simpa only [annularAreaStatistic,annularStatistic,actual_simple_sum_eq A T AC,div_pow] using
      hsq.1.div_const ((physicalArea (gs m) (ns m))^2)
  exact ⟨h1,h2,(memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr h2⟩

include AC MI in
/-- Exact original physical-area first mean. -/
theorem actual_annular_area_first_mean (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))
    (hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
    (C:ℝ)(hC:∀t,|f t|≤C):
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),annularAreaStatistic A X R j f
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (annularLimit (G:=G) lam R j f)):=by
  have ht:=(WP.V5.FiniteMean.genus_area_scale_tendsto gs ns hs hg lam hlam hd).mul
    (actual_annular_first_mean A T AC MI gs ns hg lam hlam hd R hR j hj f hf C hC)
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 1] with m hm
  have hg0:(gs m:ℝ)≠0:=by exact_mod_cast (show gs m≠0 by omega)
  simp only [annularAreaStatistic,integral_div]
  field_simp [hg0]

include AC B MI in
/-- Exact physical-area COMPLETE second moment has the square of the
same annular limit as its limit. -/
theorem actual_annular_area_second_mean (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))
    (hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
    (C:ℝ)(hC:∀t,|f t|≤C):
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),(annularAreaStatistic A X R j f)^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 ((annularLimit (G:=G) lam R j f)^2)):=by
  have ht:=((WP.V5.FiniteMean.genus_area_scale_tendsto gs ns hs hg lam hlam hd).pow 2).mul
    (actual_annular_second_mean A T AC B MI gs ns hg lam hlam hd R hR j hj f hf C hC)
  have he:(1/(2*Real.pi*(2+lam)))^2*
      (∫t in Icc (0:ℝ) R,annularWeight R j f t*t*positivePlanarDensity P G lam t)^2=
      (annularLimit (G:=G) lam R j f)^2:=by unfold annularLimit;ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 1] with m hm
  have hg0:(gs m:ℝ)≠0:=by exact_mod_cast (show gs m≠0 by omega)
  simp only [annularAreaStatistic,div_pow,integral_div]
  field_simp [hg0]

include AC B MI in
/-- COMPLETE actual annular concentration for every bounded Borel test.
No two-root asymptotic, variance, wanted bound or solution field is input. -/
theorem actual_annular_centered_l2 (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))
    (hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
    (C:ℝ)(hC:∀t,|f t|≤C):
    (∀ᶠm:ℕ in atTop,MemLp
      (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>annularAreaStatistic A X R j f)
      2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      (annularAreaStatistic A X R j f-annularLimit (G:=G) lam R j f)^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)):=by
  have hI:=actual_annular_eventual_integrability A T AC B MI gs ns hg lam hlam hd R hR j hj f hf C hC
  refine ⟨hI.mono (fun _ h=>h.2.2),?_⟩
  let a:ℝ:=annularLimit (G:=G) lam R j f
  have h1:=actual_annular_area_first_mean A T AC MI gs ns hs hg lam hlam hd R hR j hj f hf C hC
  have h2:=actual_annular_area_second_mean A T AC B MI gs ns hs hg lam hlam hd R hR j hj f hf C hC
  have ht:=(h2.sub (h1.const_mul (2*a))).add_const (a^2)
  have hz:a^2-(2*a)*a+a^2=0:=by ring
  change Tendsto _ _ (𝓝 (a^2-(2*a)*a+a^2)) at ht
  rw [hz] at ht
  apply ht.congr'
  filter_upwards [hI,eventual_wp_probability (G:=G) gs ns hg lam hlam hd] with m hint hprob
  let _ := hprob
  exact (centered_square_integrable_and_integral _ _ a hint.1 hint.2.1).2.symm

end WP.V5.Local.AnnularVariance
