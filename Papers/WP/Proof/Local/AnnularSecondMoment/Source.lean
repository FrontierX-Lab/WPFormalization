import Papers.WP.Proof.Local.AnnularSecondMoment.Moments

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.AnnularVariance
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.AnnularMean WP.V5.Stage1.SimpleTruncatedMoments
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral WP.V5.Local.ParabolicMean
open WP.V5.Stage1.PositiveTupleSplit WP.V5.Stage1.CyclicModels
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}(A:AmbientRealization H)
 (T:MulticurveTopology.{0,v,w,z} G H)(AC:AmbientCurveCompatibility A T)
 (B:SourceBundle A AC.complete_domain)(MI:MirzakhaniIntegration G H T)

/-- The literal ORIGINAL W.6 annular term, with actual physical-area
normalization. Its U already counts primitive inverse orientations. -/
def originalAnnularStatistic {g n:ℕ}(X:G.Moduli g n (fun _=>0))
    (R:ℝ)(j:ℕ)(f:WindowTuple R j→ℝ):ℝ:=
  (∑'gamma:SimpleCurve (A.model g n X),
    hyperbolicSignedFibre ((A.model g n X).curves.length gamma.val)
      ((A.model g n X).curves.representative gamma.val).period_pos
      R j (extendWindowTest f))/physicalArea g n

/-- Exact original raw sum = actual catalogue on EACH individual surface.
This is not an identification made only after taking WP expectations. -/
theorem original_annular_statistic_eq {g n:ℕ}(X:G.Moduli g n (fun _=>0))
    (R:ℝ)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ):
    originalAnnularStatistic A X R j f=annularAreaStatistic A X R j f:=by
  unfold originalAnnularStatistic annularAreaStatistic annularStatistic
  rw [source_annular_sum_eq _ R j hj f]

include B in
/-- The scalar denominator is the SAME original surface's true total area,
proved from its source Gauss--Bonnet identity. -/
theorem original_annular_physical_area {g n:ℕ}(hs:WP.Stable g n)
    (X:G.Moduli g n (fun _=>0))(R:ℝ)(j:ℕ)(f:WindowTuple R j→ℝ):
    originalAnnularStatistic A X R j f=
      (∑'gamma:SimpleCurve (A.model g n X),
        hyperbolicSignedFibre ((A.model g n X).curves.length gamma.val)
          ((A.model g n X).curves.representative gamma.val).period_pos
          R j (extendWindowTest f))/((A.model g n X).surface.area univ).toReal:=by
  rw [WP.V5.FiniteMean.actual_ambient_area B g n hs X]
  rfl

include AC B MI in
/-- Variance of the actual complete physical annular statistic vanishes,
using its true first/second moments and actual L2 membership. -/
theorem actual_annular_variance_zero (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))
    (hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
    (C:ℝ)(hC:∀t,|f t|≤C):
    Tendsto (fun m=>ProbabilityTheory.variance
      (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>annularAreaStatistic A X R j f)
      (wpProbability G (gs m) (ns m))) atTop (𝓝 (0:ℝ)):=by
  have h1:=actual_annular_area_first_mean A T AC MI gs ns hs hg lam hlam hd R hR j hj f hf C hC
  have h2:=actual_annular_area_second_mean A T AC B MI gs ns hs hg lam hlam hd R hR j hj f hf C hC
  have ht:=h2.sub (h1.pow 2)
  simp only [sub_self] at ht
  apply ht.congr'
  filter_upwards [actual_annular_eventual_integrability A T AC B MI gs ns hg lam hlam hd R hR j hj f hf C hC,
    eventual_wp_probability (G:=G) gs ns hg lam hlam hd] with m hint hprob
  let _ := hprob
  exact (ProbabilityTheory.variance_eq_sub hint.2.2).symm

include AC B MI in
/-- The actual ORIGINAL annular component has L2 concentration about its
OWN actual WP mean, precisely the covariance handoff needed in W.5. The
nonannular component and full hV are not conclusions of this theorem. -/
theorem original_annular_centered_variance_zero
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)(hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
    (C:ℝ)(hC:∀t,|f t|≤C):
    (∀ᶠm:ℕ in atTop,MemLp
      (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>originalAnnularStatistic A X R j f)
      2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      (originalAnnularStatistic A X R j f-
        ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),originalAnnularStatistic A Z R j f
          ∂wpProbability G (gs m) (ns m))^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)):=by
  have hI:=actual_annular_eventual_integrability A T AC B MI gs ns hg lam hlam hd R hR j hj f hf C hC
  constructor
  · filter_upwards [hI] with m hint
    simpa only [original_annular_statistic_eq A _ R j hj f] using hint.2.2
  · have ht:=actual_annular_variance_zero A T AC B MI gs ns hs hg lam hlam hd R hR j hj f hf C hC
    apply ht.congr'
    filter_upwards [hI] with m hint
    rw [ProbabilityTheory.variance_eq_integral hint.1.aemeasurable]
    simp only [original_annular_statistic_eq A _ R j hj f]

include AC B MI in
/-- The same original raw statistic also converges in L2 to the EXACT
same physical-area annular term in the already proved factorial mean. -/
theorem original_annular_mean_square_zero
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)(hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
    (C:ℝ)(hC:∀t,|f t|≤C):
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      (originalAnnularStatistic A X R j f-annularLimit (G:=G) lam R j f)^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)):=by
  have ht:=(actual_annular_centered_l2 A T AC B MI gs ns hs hg lam hlam hd R hR j hj f hf C hC).2
  simpa only [original_annular_statistic_eq A _ R j hj f] using ht

include MI in
/-- Paper-facing source: the ordinary W0 identifies this SAME original
G.wpProbability with the actual WP orbifold law. It contains no variance,
concentration or tuple-mean field. All new statistics are conclusions. -/
theorem source_annular_concentration
    (_W0:WP.V5.Local.WPSource.ClassicalWPSource B)
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)(hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
    (C:ℝ)(hC:∀t,|f t|≤C):
    (∀ᶠm:ℕ in atTop,MemLp
      (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>originalAnnularStatistic A X R j f)
      2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      (originalAnnularStatistic A X R j f-
        ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),originalAnnularStatistic A Z R j f
          ∂wpProbability G (gs m) (ns m))^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)):=by
  exact original_annular_centered_variance_zero A T AC B MI gs ns hs hg lam hlam hd R hR j hj f hf C hC

end WP.V5.Local.AnnularVariance
