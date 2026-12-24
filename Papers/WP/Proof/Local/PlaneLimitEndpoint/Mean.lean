import Papers.WP.Proof.Local.PlaneLimitEndpoint.Model
import Papers.WP.Proof.Local.ParabolicMean.Source
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Weight
import Papers.WP.Proof.Local.ActualCompleteKernelMean.Finite
import Papers.WP.Proof.Local.ActualFiniteDensityMean.Total
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.UniformCount

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u v w z
open Set Filter MeasureTheory
open scoped BigOperators Classical Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.PlaneEndpoint
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.SourceSlotRealization WP.Critical WP.V5.RootRegularity WP.V5.CompleteMean
open WP.V5.Stage1.LeadingLimit WP.V5.NativeRootBudget WP.V5.OuterAssembly
open WP.V5.RootFunctional WP.V5.Stage1.PositivePlanar
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.GlobalAllocation WP.V5.SourceLabels
open WP.V5.Stage1.AnnularBound WP.V5.AnnularMean

private lemma positive_density_sequence (lam:ℝ)(hlam:0≤lam):
    Tendsto (fun m:ℕ=>(Nat.floor (lam*(m:ℝ)):ℝ)/(m:ℝ)) atTop (𝓝 lam):=by
  simpa only [Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop hlam).comp tendsto_natCast_atTop_atTop

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))

include hF in
/-- Actual original root integral, physical Jacobian, and SAME model: one
bound for all positive densities near zero and all original unit tests. -/
theorem actual_fixed_pattern_bounded
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j){k:ℕ}(p:SlotPattern k)
    (h a:ℕ)(st:WP.Stable h (a+k))(hBudget:2*h+a+k≤rootCap R j+2):
    ∃B:ℝ,0≤B ∧∀lam:ℝ,0<lam→XR (densityY lam)≤1→
      ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      Integrable (fun y:PositiveLengths (Fintype.card p.Edge)=>
        (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property
          R hR j hj f/wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*
        (∏e,y.val e)*fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val)
        (orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) ∧
      |fixedPatternIntegral F p h a st lam R hR j hj f|≤B := by
  let W:ℝ:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  have hW:0≤W:=by dsimp only [W];positivity
  have hst:WP.Stable h ((skeleton p).degree (root p)+a):=by
    simpa only [WP.V5.GlobalAllocation.source_root_degree,Nat.add_comm] using st
  have hCover:∀e:Fin (Fintype.card p.Edge),
    (skeleton p).edgeVertex (e,0)∈({root p}:Finset _) ∨
      (skeleton p).edgeVertex (e,1)∈({root p}:Finset _):=by
    intro e
    obtain ⟨b,hb⟩:=skeleton_star p e
    fin_cases b
    · exact Or.inl (Finset.mem_singleton.mpr hb)
    · exact Or.inr (Finset.mem_singleton.mpr hb)
  obtain ⟨CK,hCK,hModel⟩:=one_root_fixed_model_bounded P G (skeleton p) (skeleton_connected p)
    (root p) (fun _=>h) (fun _=>a) hst hCover W hW
  obtain ⟨C0,hC0,hBound⟩:=actual_signed_density_error_bound W0 S F hF R hR j hj
  refine ⟨C0*1*W^(Fintype.card p.Edge)*CK*
      (orderedLengthMeasure (Fintype.card p.Edge) W).real Set.univ,by positivity,?_⟩
  intro lam hlam hx1 f hf
  have hM:=measurable_original_fixedModel (G:=G) p h a st (fun m=>m)
    (fun m=>Nat.floor (lam*(m:ℝ))) tendsto_id lam hlam (positive_density_sequence lam hlam.le)
  have hb:∀y:PositiveLengths (Fintype.card p.Edge),y∈physicalBox (Fintype.card p.Edge) W→
    |fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val|≤CK:=by
    intro y hy
    exact hModel lam hlam hx1 y.val (fun e=>⟨(y.property e).le,hy e⟩)
  have hh:=hBound k p h a st hBudget f 1 zero_le_one hf CK _ hCK.le hM hb
  exact ⟨hh.1,hh.2⟩

private def UniformBound {T:Type*}(Q:T→Prop)(f:T→ℝ):Prop:=
  ∃B:ℝ,0≤B ∧∀t:T,Q t→|f t|≤B
private lemma uniformBound_zero {T:Type*}(Q:T→Prop):UniformBound Q (fun _=>0):=
  ⟨0,le_rfl,by simp⟩
private lemma uniformBound_const_mul {T:Type*}(Q:T→Prop)(f:T→ℝ)(c:ℝ)
    (h:UniformBound Q f):UniformBound Q (fun t=>c*f t):=by
  obtain ⟨B,hB,hbound⟩:=h
  refine ⟨|c| *B,mul_nonneg (abs_nonneg _) hB,?_⟩
  intro t ht
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hbound t ht) (abs_nonneg _)
private lemma uniformBound_sum {T I:Type*}[Fintype I](Q:T→Prop)(f:I→T→ℝ)
    (h:∀i,UniformBound Q (f i)):UniformBound Q (fun t=>∑i,f i t):=by
  choose B hB hbound using h
  refine ⟨∑i,B i,Finset.sum_nonneg (fun i _=>hB i),?_⟩
  intro t ht
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _=>hbound i t ht))

include hF in
/-- The original full finite root/genus/cusp/pattern sum is uniformly
bounded at λ=0 before all unit Borel tests, with its literal 1/k! factors. -/
theorem actual_fixed_full_bounded (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
    ∃B:ℝ,0≤B ∧∀lam:ℝ,0<lam→XR (densityY lam)≤1→
      ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
        |fixedFullFormula F lam R hR j hj f|≤B := by
  let Q:(ℝ×BorelWindowTest R j)→Prop:=fun t=>
    0<t.1 ∧XR (densityY t.1)≤1 ∧∀s,|t.2.val s|≤1
  have hAll:UniformBound Q (fun t=>fixedFullFormula F t.1 R hR j hj t.2):=by
    unfold fixedFullFormula
    apply uniformBound_sum
    intro k
    apply uniformBound_const_mul
    apply uniformBound_sum
    intro h
    apply uniformBound_sum
    intro a
    by_cases hBudget:2*h.val+a.val+k.val≤rootCap R j+2
    · simp only [ite_eq_left hBudget]
      apply uniformBound_sum
      intro p
      by_cases hb:p.blocks.Nonempty
      · simp only [dite_eq_left hb]
        by_cases st:WP.Stable h.val (a.val+k.val)
        · simp only [dite_eq_left st]
          obtain ⟨B,hB,hbound⟩:=actual_fixed_pattern_bounded W0 S F hF R hR j hj
            (p.exterior hb) h.val a.val st hBudget
          exact ⟨B,hB,fun t ht=>(hbound t.1 ht.1 ht.2.1 t.2 ht.2.2).2⟩
        · simp only [dite_eq_right st]
          exact uniformBound_zero _
      · simp only [dite_eq_right hb]
        exact uniformBound_zero _
    · simp only [ite_eq_right hBudget]
      exact uniformBound_zero _
  obtain ⟨B,hB,hbound⟩:=hAll
  exact ⟨B,hB,fun lam hlam hx f hf=>hbound (lam,f) ⟨hlam,hx,hf⟩⟩

include hF in
/-- The SAME actual nonannular limit-family mean, in physical frame-area
normalization, tends to zero as λ↓0. This is a family endpoint, not an
extra g,n prelimit zero-density assertion. -/
theorem actual_nonannular_plane_endpoint (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝[>] (0:ℝ),
      ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
        |lam/(2*Real.pi*(2+lam))*fixedFullFormula F lam R hR j hj f|<eps := by
  obtain ⟨B,hB,hbound⟩:=actual_fixed_full_bounded W0 S F hF R hR j hj
  have hcoef:Tendsto (fun lam:ℝ=>lam/(2*Real.pi*(2+lam))) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have hc:ContinuousAt (fun lam:ℝ=>lam/(2*Real.pi*(2+lam))) 0:=by
      fun_prop (disch:=norm_num [Real.pi_ne_zero])
    simpa only [zero_div] using hc.tendsto.mono_left nhdsWithin_le_nhds
  intro eps heps
  have hden:0<B+1:=by linarith
  filter_upwards [self_mem_nhdsWithin,
    Metric.tendsto_nhds.mp physical_saddle_tendsto_zero 1 zero_lt_one,
    Metric.tendsto_nhds.mp hcoef (eps/(B+1)) (div_pos heps hden)] with lam hlam hx hc
  intro f hf
  have hx1:XR (densityY lam)≤1:=by
    have hh:|XR (densityY lam)|<1:=by simpa only [Real.dist_eq,sub_zero] using hx
    exact (le_abs_self _).trans hh.le
  have hsmall:|lam/(2*Real.pi*(2+lam))|<eps/(B+1):=by
    simpa only [Real.dist_eq,sub_zero] using hc
  rw [abs_mul]
  calc
    _≤|lam/(2*Real.pi*(2+lam))| *B:=
      mul_le_mul_of_nonneg_left (hbound lam hlam hx1 f hf) (abs_nonneg _)
    _<eps/(B+1)*(B+1):=
      (mul_le_mul_of_nonneg_left (show B≤B+1 by linarith) (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right hsmall hden)
    _=eps:=by field_simp

/-- The SAME annular limiting physical density has a true bounded-Borel
integral and an O(λ*x) bound. q is an ordinary physical length test, not a
supplied limiting functional. -/
theorem actual_annular_integral_small (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (R:ℝ)(hR:0≤R)(K:ℝ)(hK:0≤K):
    ∃B:ℝ,0≤B ∧∀lam:ℝ,0<lam→∀q:ℝ→ℝ,Measurable q→
      (∀t∈Icc (0:ℝ) R,|q t|≤K)→
      IntegrableOn (fun t=>q t*t*positivePlanarDensity P G lam t) (Icc (0:ℝ) R) ∧
      |∫t in Icc (0:ℝ) R,q t*t*positivePlanarDensity P G lam t|≤B*lam*XR (densityY lam) := by
  obtain ⟨D,hD,hsmall⟩:=positive_planar_density_small P G R
  let mu:Measure ℝ:=volume.restrict (Icc (0:ℝ) R)
  refine ⟨K*R*D*mu.real Set.univ,by positivity,?_⟩
  intro lam hlam q hq hqK
  have hx:0<XR (densityY lam):=by
    have hh:=(WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1.1
    simpa only [show 2*(lam/2)=lam by ring] using hh
  have hu:=planar_jacobian_uniform P G (fun m=>m) (fun m=>Nat.floor (lam*(m:ℝ)))
    tendsto_id lam hlam (positive_density_sequence lam hlam.le) R hR
  have hc:=hu.continuousOn (Frequently.of_forall fun m=>
    (planar_jacobian_continuous P m (Nat.floor (lam*(m:ℝ)))).continuousOn)
  have hm:AEStronglyMeasurable (fun t=>q t*t*positivePlanarDensity P G lam t) mu:=by
    simpa only [mul_assoc,Pi.mul_def,mu] using hq.aestronglyMeasurable.mul
      (hc.aestronglyMeasurable measurableSet_Icc)
  have hb:∀ᵐt∂mu,‖q t*t*positivePlanarDensity P G lam t‖≤K*R*D*lam*XR (densityY lam):=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg ht.1,
      abs_of_nonneg (hsmall lam hlam t ht).1]
    exact (mul_le_mul (mul_le_mul (hqK t ht) ht.2 ht.1 hK)
      (hsmall lam hlam t ht).2 (hsmall lam hlam t ht).1 (mul_nonneg hK hR)).trans_eq (by ring)
  let _ : IsFiniteMeasure mu:=by dsimp only [mu];infer_instance
  refine ⟨Integrable.of_bound hm _ hb,?_⟩
  have hh:=norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs] at hh
  exact hh.trans_eq (by ring)

/-- For all physical bounded Borel length weights at once, the SAME
annular family mean in frame-area normalization tends to zero at λ↓0. -/
theorem actual_annular_plane_endpoint (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (R:ℝ)(hR:0≤R)(K:ℝ)(hK:0≤K):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝[>] (0:ℝ),
      ∀q:ℝ→ℝ,Measurable q→(∀t∈Icc (0:ℝ) R,|q t|≤K)→
        |(2*Real.pi*(2+lam))⁻¹*
          ∫t in Icc (0:ℝ) R,q t*t*positivePlanarDensity P G lam t|<eps := by
  obtain ⟨B,hB,hbound⟩:=actual_annular_integral_small P G R hR K hK
  have hc:Tendsto (fun lam:ℝ=>(2*Real.pi*(2+lam))⁻¹) (𝓝[>] (0:ℝ))
      (𝓝 ((4*Real.pi)⁻¹)):=by
    have hcont:ContinuousAt (fun lam:ℝ=>(2*Real.pi*(2+lam))⁻¹) 0:=by
      fun_prop (disch:=norm_num [Real.pi_ne_zero])
    have he:2*Real.pi*(2+(0:ℝ))=4*Real.pi:=by ring
    simpa only [he] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hz:Tendsto (fun lam:ℝ=>|((2*Real.pi*(2+lam))⁻¹)| *(B*lam*XR (densityY lam)))
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [mul_zero,zero_mul,id_eq] using hc.abs.mul
      (((tendsto_id.const_mul B).mono_left nhdsWithin_le_nhds).mul physical_saddle_tendsto_zero)
  intro eps heps
  filter_upwards [self_mem_nhdsWithin,hz.eventually (Iio_mem_nhds heps)] with lam hlam hlt
  intro q hq hqK
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hbound lam hlam q hq hqK).2 (abs_nonneg _)).trans_lt hlt

/-- The literal parabolic U term has the same physical coefficient as the
nonannular n-scale term. One neighborhood works for every positive order
and every original unit-bounded Borel window test. -/
theorem actual_parabolic_plane_endpoint (R:ℝ):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝[>] (0:ℝ),∀j:ℕ,0<j→
      ∀f:WindowTuple R j→ℝ,Measurable f→(∀t,|f t|≤1)→
        |lam/(2*Real.pi*(2+lam))*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f|<eps := by
  obtain ⟨K,hK,hbound⟩:=WP.V5.Local.ParabolicMean.uniform_positive_parabolic_bound R
  have hc:Tendsto (fun lam:ℝ=>lam/(2*Real.pi*(2+lam))) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have hcont:ContinuousAt (fun lam:ℝ=>lam/(2*Real.pi*(2+lam))) 0:=by
      fun_prop (disch:=norm_num [Real.pi_ne_zero])
    simpa only [zero_div] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  intro eps heps
  filter_upwards [Metric.tendsto_nhds.mp hc (eps/K) (div_pos heps hK)] with lam hlam
  intro j hj f hf htest
  have hh:|lam/(2*Real.pi*(2+lam))|<eps/K:=by
    simpa only [Real.dist_eq,sub_zero] using hlam
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hbound j hj f hf htest) (abs_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_right hh hK).trans_eq (div_mul_cancel₀ eps hK.ne'))

/-- In particular the annular endpoint acts on the original cyclic fibre
U_{j,L}(f), with one density neighborhood before ALL positive orders and
ALL original unit-bounded Borel tests. -/
theorem actual_annular_window_plane_endpoint (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (R:ℝ)(hR:0≤R):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝[>] (0:ℝ),∀j:ℕ,0<j→
      ∀f:WindowTuple R j→ℝ,Measurable f→(∀t,|f t|≤1)→
        |(2*Real.pi*(2+lam))⁻¹*
          ∫t in Icc (0:ℝ) R,annularWeight R j f t*t*positivePlanarDensity P G lam t|<eps := by
  obtain ⟨K,hK,hbound⟩:=all_order_uniform_annular_weights R
  intro eps heps
  filter_upwards [actual_annular_plane_endpoint P G R hR K hK.le eps heps] with lam hlam
  intro j hj f hf htest
  have hh:=hbound j hj f hf htest
  exact hlam _ hh.1 (fun t _=>hh.2.2 t)

include hF in
/-- The literal three-part SAME-F limit family tends to the plane endpoint
on every positive-order original unit Borel test. This expression is the
sum of the actual parabolic, annular, and complete nonannular terms, with
physical normalizations exactly once; no zero replacement functional is
introduced. -/
theorem actual_total_plane_endpoint (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝[>] (0:ℝ),
      ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
        |lam/(2*Real.pi*(2+lam))*parabolicWindowFibre R j f.val+
          (2*Real.pi*(2+lam))⁻¹*
            (∫t in Icc (0:ℝ) R,annularWeight R j f.val t*t*positivePlanarDensity P G lam t)+
          lam/(2*Real.pi*(2+lam))*fixedFullFormula F lam R hR j hj f|<eps := by
  intro eps heps
  have he:0<eps/3:=by positivity
  filter_upwards [actual_parabolic_plane_endpoint R (eps/3) he,
    actual_annular_window_plane_endpoint P G R hR (eps/3) he,
    actual_nonannular_plane_endpoint W0 S F hF R hR j hj (eps/3) he] with lam hp ha hn
  intro f hf
  have hp':=hp j hj f.val f.property.1 hf
  have ha':=ha j hj f.val f.property.1 hf
  have hn':=hn f hf
  let pval:=lam/(2*Real.pi*(2+lam))*parabolicWindowFibre R j f.val
  let aval:=(2*Real.pi*(2+lam))⁻¹*
    (∫t in Icc (0:ℝ) R,annularWeight R j f.val t*t*positivePlanarDensity P G lam t)
  let nval:=lam/(2*Real.pi*(2+lam))*fixedFullFormula F lam R hR j hj f
  change |pval+aval+nval|<eps
  change |pval|<eps/3 at hp'
  change |aval|<eps/3 at ha'
  change |nval|<eps/3 at hn'
  have hh:|pval+aval+nval|≤|pval|+|aval|+|nval|:=
    (abs_add_le (pval+aval) nval).trans (add_le_add (abs_add_le pval aval) (le_refl |nval|))
  linarith

include hF in
/-- Exact connection to the very family constructed by the actual finite
positive-density WP mean theorem. All three summands are the same data. -/
theorem actual_limit_family_plane_endpoint (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝[>] (0:ℝ),
      ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
        |WP.V5.FiniteMean.totalLimitFunctional F lam R hR j hj f|<eps := by
  simpa only [WP.V5.FiniteMean.totalLimitFunctional,one_div] using
    actual_total_plane_endpoint W0 S F hF R hR j hj

include W0 S in
/-- Common implementation: ONE actual limit family has both the original
finite-positive-density WP mean theorem and the λ↓0 plane endpoint. The
root family is constructed internally, so unrelated existential witnesses
are not substituted for one another. Positive order is kept explicit. -/
theorem exists_actual_mean_and_plane_endpoint:
    ∃L:∀(_lam R:ℝ)(_hR:0≤R)(j:ℕ)(_hj:0<j),BorelWindowTest R j→ℝ,
      (∀(T:MulticurveTopology.{0,v,w,z} G H)(_MI:MirzakhaniIntegration G H T)
        (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m)),Tendsto gs atTop atTop→
        ∀lam:ℝ,0<lam→Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)→
        ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,
        ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
          |prelimitWindowIntegral SB (gs m) (ns m) (hs m) R j f.val-L lam R hR j hj f|≤eps) ∧
      ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝[>] (0:ℝ),
        ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→|L lam R hR j hj f|<eps := by
  obtain ⟨F,hRep,hMean⟩:=WP.V5.FiniteMean.exists_actual_source_mean_finite_density_model SB W0 S
  exact ⟨fun lam R hR j hj f=>WP.V5.FiniteMean.totalLimitFunctional F lam R hR j hj f,
    hMean,fun R hR j hj=>actual_limit_family_plane_endpoint W0 S F hRep R hR j hj⟩

end WP.V5.Local.PlaneEndpoint
