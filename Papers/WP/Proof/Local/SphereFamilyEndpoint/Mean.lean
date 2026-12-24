import Papers.WP.Proof.Local.SphereFamilyEndpoint.Model
import Papers.WP.Proof.Local.PlaneLimitEndpoint.Mean
import Papers.WP.Proof.Local.ActualFiniteDensityMean.Total

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe v w z
open Set Filter MeasureTheory
open scoped BigOperators Classical Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.SphereFamily
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.SourceSlotRealization WP.Critical WP.V5.RootRegularity WP.V5.CompleteMean
open WP.V5.Stage1.LeadingLimit WP.V5.NativeRootBudget WP.V5.OuterAssembly
open WP.V5.RootFunctional WP.V5.Stage1.PositivePlanar WP.V5.SourceUnbox
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.GlobalAllocation WP.V5.SourceLabels
open WP.V5.Stage1.AnnularBound WP.V5.AnnularMean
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

/-- Original root integral and ONE physical Jacobian, with the SAME
native candidate model at the critical parameters. -/
def criticalPatternIntegral {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
  ∫y:PositiveLengths (Fintype.card p.Edge),
    (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
      wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*
      criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val
    ∂orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))

/-- Entire original finite source sum; all pattern, genus and cusp
allocation branches and 1/k! factors are retained literally. -/
def criticalFullFormula (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
  ∑k:Fin (rootCap R j+3),(k.val.factorial:ℝ)⁻¹*
    ∑h:Fin (rootCap R j+3),∑a:Fin (rootCap R j+3),
      if 2*h.val+a.val+k.val≤rootCap R j+2 then
        ∑p:FullSlotPattern k.val,if hb:p.blocks.Nonempty then
          if st:WP.Stable h.val (a.val+k.val) then
            criticalPatternIntegral F (p.exterior hb) h.val a.val st R hR j hj f else 0
          else 0
      else 0

private lemma positive_density_sequence (lam:ℝ)(hlam:0≤lam):
    Tendsto (fun m:ℕ=>(Nat.floor (lam*(m:ℝ)):ℝ)/(m:ℝ)) atTop (𝓝 lam):=by
  simpa only [Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop hlam).comp tendsto_natCast_atTop_atTop

/-- Source graph properties are produced from the original SlotPattern. -/
theorem source_model_infinity_uniform {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
    (W:ℝ)(hW:0≤W):
    TendstoUniformlyOn
      (fun (lam:ℝ)(y:PositiveLengths (Fintype.card p.Edge))=>
        fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val)
      (fun y=>criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val)
      atTop (physicalBox (Fintype.card p.Edge) W):=by
  have hRoot:∀i∈({root p}:Finset _),WP.Stable h ((skeleton p).degree i+a):=by
    intro i hi
    have hi':i=root p:=Finset.mem_singleton.mp hi
    subst i
    simpa only [source_root_degree,Nat.add_comm] using st
  have hu:=actual_model_infinity_uniform P G (skeleton p) (skeleton_connected p)
    {root p} (Finset.singleton_nonempty _) (fun _=>h) (fun _=>a) hRoot W hW
  exact (hu.comp Subtype.val).mono (fun y hy e=>⟨(y.property e).le,hy e⟩)

/-- The actual critical kernel is Borel, via genuine original subcritical
kernels. No boundary measurability premise is added. -/
theorem measurable_source_criticalModel {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k)):
    Measurable (fun y:PositiveLengths (Fintype.card p.Edge)=>
      criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val):=by
  have hTop:Tendsto (fun m:ℕ=>(m:ℝ)+1) atTop atTop:=
    tendsto_atTop_mono (fun m=>by linarith) tendsto_natCast_atTop_atTop
  apply measurable_of_tendsto_metrizable
    (fun m=>measurable_original_fixedModel (G:=G) p h a st (fun n=>n)
      (fun n=>Nat.floor (((m:ℝ)+1)*(n:ℝ))) tendsto_id ((m:ℝ)+1) (by positivity)
      (positive_density_sequence _ (by positivity)))
  apply tendsto_pi_nhds.mpr
  intro y
  let W:ℝ:=∑e,y.val e
  have hW:0≤W:=Finset.sum_nonneg (fun e _=>(y.property e).le)
  have hy:y∈physicalBox (Fintype.card p.Edge) W:=by
    intro e
    exact Finset.single_le_sum (fun i _=>(y.property i).le) (Finset.mem_univ e)
  simpa only [Function.comp_def] using ((source_model_infinity_uniform p h a st W hW).tendsto_at hy).comp hTop

/-- A true whole-box bound on the actual critical source kernel, including
zero boundary faces. It is obtained from the proved uniform limit. -/
theorem bounded_source_criticalModel {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
    (W:ℝ)(hW:0≤W):
    ∃C:ℝ,0≤C ∧∀y:PositiveLengths (Fintype.card p.Edge),y∈physicalBox (Fintype.card p.Edge) W→
      |criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val|≤C:=by
  have hu:=source_model_infinity_uniform (G:=G) p h a st W hW
  obtain ⟨lam,hlam,hclose⟩:=((eventually_gt_atTop (0:ℝ)).and
    (Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one)).exists
  obtain ⟨C,hC,hBound⟩:=bounded_original_fixedModel (G:=G) p h a st (fun m=>m)
    (fun m=>Nat.floor (lam*(m:ℝ))) tendsto_id lam hlam (positive_density_sequence lam hlam.le) W hW
  refine ⟨C+1,by linarith,?_⟩
  intro y hy
  have hh:|criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val-
      fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val|≤1:=by
    simpa only [Real.dist_eq] using (hclose y hy).le
  have hb:=hBound y hy
  let X:=criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val
  let Y:=fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val
  change |X|≤C+1
  change |X-Y|≤1 at hh
  change |Y|≤C at hb
  have ha:|X|≤|X-Y|+|Y|:=by
    calc
      _=|(X-Y)+Y|:=by congr 1;ring
      _≤_:=abs_add_le _ _
  linarith


include hF in
/-- The critical source integral is genuinely integrable and uniformly
bounded before all original unit Borel tests. -/
theorem critical_pattern_integrable_bound (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))(hBudget:2*h+a+k≤rootCap R j+2):
    ∃B:ℝ,0≤B ∧∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      Integrable (fun y:PositiveLengths (Fintype.card p.Edge)=>
        (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
          wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*
          criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val)
        (orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) ∧
      |criticalPatternIntegral F p h a st R hR j hj f|≤B:=by
  let W:ℝ:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  have hW:0≤W:=by dsimp only [W];positivity
  obtain ⟨C,hC,hBound⟩:=actual_signed_density_error_bound W0 S F hF R hR j hj
  obtain ⟨CK,hCK,hKernel⟩:=bounded_source_criticalModel (G:=G) p h a st W hW
  refine ⟨C*1*W^(Fintype.card p.Edge)*CK*(orderedLengthMeasure (Fintype.card p.Edge) W).real Set.univ,
    by positivity,?_⟩
  intro f hf
  exact hBound k p h a st hBudget f 1 zero_le_one hf CK _ hCK
    (measurable_source_criticalModel p h a st) hKernel

include hF in
/-- The actual original fixed-pattern integral converges to its actual
critical integral uniformly before ALL original unit-bounded Borel tests.
Both integrals are proved integrable, rather than relying on defaults. -/
theorem actual_pattern_infinity_uniform (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))(hBudget:2*h+a+k≤rootCap R j+2):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in atTop,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      |fixedPatternIntegral F p h a st lam R hR j hj f-
        criticalPatternIntegral F p h a st R hR j hj f|≤eps:=by
  let W:ℝ:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  let mu:=orderedLengthMeasure (Fintype.card p.Edge) W
  have hW:0≤W:=by dsimp only [W];positivity
  have hu:=source_model_infinity_uniform (G:=G) p h a st W hW
  obtain ⟨C,hC,hBound⟩:=actual_signed_density_error_bound W0 S F hF R hR j hj
  obtain ⟨_BC,_hBC,hIC⟩:=critical_pattern_integrable_bound W0 S F hF R hR j hj p h a st hBudget
  let B:ℝ:=C*1*W^(Fintype.card p.Edge)*mu.real Set.univ
  have hB:0≤B:=by dsimp only [B];positivity
  intro eps heps
  let delta:ℝ:=eps/(B+1)
  have hd:0<delta:=div_pos heps (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu delta hd,eventually_gt_atTop (0:ℝ)] with lam hlam hpos
  intro f hf
  let K:PositiveLengths (Fintype.card p.Edge)→ℝ:=fun y=>
    fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val
  let KC:PositiveLengths (Fintype.card p.Edge)→ℝ:=fun y=>
    criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val
  have hM:Measurable K:=measurable_original_fixedModel (G:=G) p h a st (fun m=>m)
    (fun m=>Nat.floor (lam*(m:ℝ))) tendsto_id lam hpos (positive_density_sequence lam hpos.le)
  have hMC:Measurable KC:=measurable_source_criticalModel p h a st
  have hb:∀y∈physicalBox (Fintype.card p.Edge) W,|(K-KC) y|≤delta:=by
    intro y hy
    simpa only [K,KC,Pi.sub_apply,Real.dist_eq,abs_sub_comm] using (hlam y hy).le
  have hh:=(hBound k p h a st hBudget f 1 zero_le_one hf delta (K-KC) hd.le (hM.sub hMC) hb).2
  have hIN:=(original_pattern_signed_uniform W0 S F hF R hR j hj p h a st hBudget
    (fun m=>m) (fun m=>Nat.floor (lam*(m:ℝ))) tendsto_id lam hpos
    (positive_density_sequence lam hpos.le)).1 f hf
  have hICC:=(hIC f hf).1
  have he:(fun y:PositiveLengths (Fintype.card p.Edge)=>
      (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
        wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*(K-KC) y)=
    (fun y=>(sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
        wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*K y-
      (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
        wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*KC y):=by
    funext y
    simp only [Pi.sub_apply]
    ring
  rw [he,integral_sub hIN hICC] at hh
  change |fixedPatternIntegral F p h a st lam R hR j hj f-
    criticalPatternIntegral F p h a st R hR j hj f|≤
      C*1*W^(Fintype.card p.Edge)*delta*mu.real Set.univ at hh
  have hE:|fixedPatternIntegral F p h a st lam R hR j hj f-
      criticalPatternIntegral F p h a st R hR j hj f|≤B*delta:=by
    exact hh.trans_eq (by dsimp only [B];ring)
  apply hE.trans
  dsimp only [delta]
  rw [←mul_div_assoc]
  exact (div_le_iff₀ (by linarith:0<B+1)).mpr (by nlinarith)

private def UniformLimit {T:Type*}(Q:T→Prop)(f:ℝ→T→ℝ)(L:T→ℝ):Prop:=
  ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in atTop,∀t:T,Q t→|f lam t-L t|≤eps
private lemma uniformLimit_zero {T:Type*}(Q:T→Prop):
    UniformLimit Q (fun _ _=>0) (fun _=>0):=by
  intro eps heps
  exact Eventually.of_forall (fun _ _ _=>by simpa using heps.le)
private lemma uniformLimit_const_mul {T:Type*}(Q:T→Prop)(f:ℝ→T→ℝ)(L:T→ℝ)
    (c:ℝ)(h:UniformLimit Q f L):UniformLimit Q (fun lam t=>c*f lam t) (fun t=>c*L t):=by
  intro eps heps
  have hden:0 < |c|+1:=by positivity
  filter_upwards [h (eps/(|c|+1)) (div_pos heps hden)] with lam hlam
  intro t ht
  rw [←mul_sub,abs_mul]
  calc
    _≤|c| *(eps/(|c|+1)):=mul_le_mul_of_nonneg_left (hlam t ht) (abs_nonneg _)
    _≤eps:=by rw [←mul_div_assoc];exact (div_le_iff₀ hden).mpr (by nlinarith)
private lemma uniformLimit_sum {T I:Type*}[Fintype I](Q:T→Prop)(f:I→ℝ→T→ℝ)(L:I→T→ℝ)
    (h:∀i,UniformLimit Q (f i) (L i)):
    UniformLimit Q (fun lam t=>∑i,f i lam t) (fun t=>∑i,L i t):=by
  intro eps heps
  let D:ℝ:=Fintype.card I+1
  have hD:0<D:=by dsimp only [D];positivity
  have hi:∀i,∀ᶠlam:ℝ in atTop,∀t:T,Q t→|f i lam t-L i t|≤eps/D:=
    fun i=>h i _ (div_pos heps hD)
  have hall:∀ᶠlam:ℝ in atTop,∀i∈(Finset.univ:Finset I),∀t:T,Q t→|f i lam t-L i t|≤eps/D:=
    (Finset.eventually_all _).mpr (fun i _=>hi i)
  filter_upwards [hall] with lam hlam
  intro t ht
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑i:I,|f i lam t-L i t|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑_i:I,eps/D:=Finset.sum_le_sum (fun i _=>hlam i (Finset.mem_univ _) t ht)
    _=(Fintype.card I:ℝ)*eps/D:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring
    _≤eps:=(div_le_iff₀ hD).mpr (by dsimp only [D];nlinarith)

include hF in
/-- The complete original finite sum converges to the SAME critical
parameter sum, uniformly in all original unit Borel tests. -/
theorem actual_full_infinity_uniform (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in atTop,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      |fixedFullFormula F lam R hR j hj f-criticalFullFormula F R hR j hj f|≤eps:=by
  let Q:BorelWindowTest R j→Prop:=fun f=>∀t,|f.val t|≤1
  have hAll:UniformLimit Q (fun lam f=>fixedFullFormula F lam R hR j hj f)
      (fun f=>criticalFullFormula F R hR j hj f):=by
    unfold fixedFullFormula criticalFullFormula
    apply uniformLimit_sum
    intro k
    apply uniformLimit_const_mul
    apply uniformLimit_sum
    intro h
    apply uniformLimit_sum
    intro a
    by_cases hBudget:2*h.val+a.val+k.val≤rootCap R j+2
    · simp only [ite_eq_left hBudget]
      apply uniformLimit_sum
      intro p
      by_cases hb:p.blocks.Nonempty
      · simp only [dite_eq_left hb]
        by_cases st:WP.Stable h.val (a.val+k.val)
        · simp only [dite_eq_left st]
          exact actual_pattern_infinity_uniform W0 S F hF R hR j hj (p.exterior hb) h.val a.val st hBudget
        · simp only [dite_eq_right st]
          exact uniformLimit_zero _
      · simp only [dite_eq_right hb]
        exact uniformLimit_zero _
    · simp only [ite_eq_right hBudget]
      exact uniformLimit_zero _
  exact hAll

private def UniformBound {T:Type*}(Q:T→Prop)(f:T→ℝ):Prop:=
  ∃B:ℝ,0≤B ∧∀t:T,Q t→|f t|≤B
private lemma uniformBound_zero {T:Type*}(Q:T→Prop):UniformBound Q (fun _=>0):=
  ⟨0,le_rfl,by simp⟩
private lemma uniformBound_const_mul {T:Type*}(Q:T→Prop)(f:T→ℝ)(c:ℝ)
    (h:UniformBound Q f):UniformBound Q (fun t=>c*f t):=by
  obtain ⟨B,hB,hbound⟩:=h
  exact ⟨|c| *B,mul_nonneg (abs_nonneg _) hB,fun t ht=>by
    rw [abs_mul];exact mul_le_mul_of_nonneg_left (hbound t ht) (abs_nonneg _)⟩
private lemma uniformBound_sum {T I:Type*}[Fintype I](Q:T→Prop)(f:I→T→ℝ)
    (h:∀i,UniformBound Q (f i)):UniformBound Q (fun t=>∑i,f i t):=by
  choose B hB hbound using h
  refine ⟨∑i,B i,Finset.sum_nonneg (fun i _=>hB i),?_⟩
  intro t ht
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _=>hbound i t ht))

include hF in
/-- A genuine common norm bound for the critical full functional before
all original unit tests, proved from the actual integrals and finite sum. -/
theorem critical_full_bounded (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
    ∃B:ℝ,0≤B ∧∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      |criticalFullFormula F R hR j hj f|≤B:=by
  let Q:BorelWindowTest R j→Prop:=fun f=>∀t,|f.val t|≤1
  have hAll:UniformBound Q (fun f=>criticalFullFormula F R hR j hj f):=by
    unfold criticalFullFormula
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
          obtain ⟨B,hB,hbound⟩:=critical_pattern_integrable_bound W0 S F hF R hR j hj
            (p.exterior hb) h.val a.val st hBudget
          exact ⟨B,hB,fun f hf=>(hbound f hf).2⟩
        · simp only [dite_eq_right st]
          exact uniformBound_zero _
      · simp only [dite_eq_right hb]
        exact uniformBound_zero _
    · simp only [ite_eq_right hBudget]
      exact uniformBound_zero _
  exact hAll

private lemma uniformLimit_rescale {T:Type*}(Q:T→Prop)(f:ℝ→T→ℝ)(L:T→ℝ)
    (hf:UniformLimit Q f L)(C:ℝ)(hC:0≤C)(hb:∀t:T,Q t→|L t|≤C)
    (cs:ℝ→ℝ)(c:ℝ)(hc:Tendsto cs atTop (𝓝 c)):
    UniformLimit Q (fun lam t=>cs lam*f lam t) (fun t=>c*L t):=by
  intro eps heps
  let D:ℝ:=|c|+C+2
  have hD:0<D:=by dsimp only [D];positivity
  let delta:ℝ:=eps/D
  have hd:0<delta:=div_pos heps hD
  have hCoeff:∀ᶠlam:ℝ in atTop,|cs lam-c|≤delta:=by
    filter_upwards [Metric.tendsto_nhds.mp hc delta hd] with lam hlam
    exact (show |cs lam-c|<delta by simpa only [Real.dist_eq] using hlam).le
  have hCB:∀ᶠlam:ℝ in atTop,|cs lam|≤|c|+1:=by
    filter_upwards [(tendsto_order.mp hc.abs).2 (|c|+1) (by linarith)] with lam hlam
    exact hlam.le
  filter_upwards [hf delta hd,hCoeff,hCB] with lam hfn hcn hcb
  intro t ht
  calc
    |cs lam*f lam t-c*L t|=|cs lam*(f lam t-L t)+(cs lam-c)*L t|:=by congr 1;ring
    _≤|cs lam| *|f lam t-L t|+|cs lam-c| *|L t|:=by
      simpa only [abs_mul] using abs_add_le (cs lam*(f lam t-L t)) ((cs lam-c)*L t)
    _≤(|c|+1)*delta+delta*C:=add_le_add
      (mul_le_mul hcb (hfn t ht) (abs_nonneg _) (by positivity))
      (mul_le_mul hcn (hb t ht) (abs_nonneg _) hd.le)
    _≤D*delta:=by dsimp only [D];nlinarith
    _=eps:=by dsimp only [delta];exact mul_div_cancel₀ eps hD.ne'

include hF in
/-- The actual nonannular family mean has its critical parameter limit,
with the physical area coefficient tending to 1/(2π) exactly once. -/
theorem actual_nonannular_infinity_uniform (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in atTop,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      |lam/(2*Real.pi*(2+lam))*fixedFullFormula F lam R hR j hj f-
        (1/(2*Real.pi))*criticalFullFormula F R hR j hj f|≤eps:=by
  obtain ⟨C,hC,hBound⟩:=critical_full_bounded W0 S F hF R hR j hj
  exact uniformLimit_rescale (fun f:BorelWindowTest R j=>∀t,|f.val t|≤1)
    (fun lam f=>fixedFullFormula F lam R hR j hj f) (fun f=>criticalFullFormula F R hR j hj f)
    (actual_full_infinity_uniform W0 S F hF R hR j hj) C hC hBound
    (fun lam=>lam/(2*Real.pi*(2+lam))) (1/(2*Real.pi)) area_cusp_coefficient_tendsto

private lemma uniformLimit_mul {T:Type*}(Q:T→Prop)(f g:ℝ→T→ℝ)(F G:T→ℝ)
    (hf:UniformLimit Q f F)(hg:UniformLimit Q g G)
    (CF CG:ℝ)(hCF:0≤CF)(hCG:0≤CG)(hF:∀t,Q t→|F t|≤CF)(hG:∀t,Q t→|G t|≤CG):
    UniformLimit Q (fun lam t=>f lam t*g lam t) (fun t=>F t*G t):=by
  intro eps heps
  let D:ℝ:=CF+CG+2
  have hD:0<D:=by dsimp only [D];linarith
  let delta:ℝ:=eps/D
  have hd:0<delta:=div_pos heps hD
  filter_upwards [hf delta hd,hg delta hd,hg 1 zero_lt_one] with lam hfn hgn hg1
  intro t ht
  have hgb:|g lam t|≤CG+1:=by
    have hh:=abs_add_le (g lam t-G t) (G t)
    have he:g lam t-G t+G t=g lam t:=by ring
    rw [he] at hh
    linarith [hg1 t ht,hG t ht]
  calc
    _=|(f lam t-F t)*g lam t+F t*(g lam t-G t)|:=by congr 1;ring
    _≤|f lam t-F t| *|g lam t|+|F t| *|g lam t-G t|:=by
      simpa only [abs_mul] using abs_add_le ((f lam t-F t)*g lam t) (F t*(g lam t-G t))
    _≤delta*(CG+1)+CF*delta:=add_le_add
      (mul_le_mul (hfn t ht) hgb (abs_nonneg _) hd.le)
      (mul_le_mul (hF t ht) (hgn t ht) (abs_nonneg _) hCF)
    _≤D*delta:=by dsimp only [D];nlinarith
    _=eps:=by dsimp only [delta];exact mul_div_cancel₀ eps hD.ne'

/-- The original annular limiting density in physical frame-area scale
at xc,Y0; the factor 1/(2π P xc) is included exactly once. -/
def criticalAnnularDensity (L:ℝ):ℝ:=
  (1/((2*Real.pi)*(2*Real.pi^2)*xCritical))*boundaryFactor y₀ L*
    (WP.Task2.CoefficientsWindows.planarCapSeries P G L xCritical).re

/-- Actual normalized annular densities converge uniformly on the whole
physical interval to the same literal critical cap/profile density. -/
theorem actual_annular_density_infinity_uniform (R:ℝ)(hR:0≤R):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in atTop,∀L∈Icc (0:ℝ) R,
      |(2*Real.pi*(2+lam))⁻¹*positivePlanarDensity P G lam L-
        criticalAnnularDensity (G:=G) L|≤eps:=by
  have hxcP:0<xCritical:=WP.Analysis.xCritical_pos_parameter
  let Q:ℝ→Prop:=fun L=>L∈Icc (0:ℝ) R
  let b:ℝ→ℝ→ℝ:=fun lam L=>boundaryFactor (densityY lam) L
  let bc:ℝ→ℝ:=boundaryFactor y₀
  let K:ℝ→ℝ→ℝ:=fun lam L=>(WP.Task2.CoefficientsWindows.planarCapSeries P G L (XR (densityY lam))).re
  let KC:ℝ→ℝ:=fun L=>(WP.Task2.CoefficientsWindows.planarCapSeries P G L xCritical).re
  have hb:UniformLimit Q b bc:=by
    intro eps heps
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (boundary_product_infinity_uniform 1 R) eps heps] with lam hlam
    intro L hL
    have hh:=hlam (fun _=>L) (fun _=>hL)
    simpa only [Fin.prod_univ_one,Real.dist_eq,abs_sub_comm] using hh.le
  have hK:UniformLimit Q K KC:=by
    intro eps heps
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (planar_cap_infinity_uniform P G R hR) eps heps] with lam hlam
    intro L hL
    simpa only [Real.dist_eq,abs_sub_comm] using (hlam L hL).le
  obtain ⟨D,hD,hDB⟩:=boundaryFactor_uniform_compact_bound R
  have hbc:∀L,Q L→|bc L|≤D:=by
    intro L hL
    rw [abs_of_pos (boundaryFactor_pos _ _)]
    exact hDB y₀ ⟨WP.y₀_pos.le,le_rfl⟩ L hL
  obtain ⟨M,hM,hMB⟩:=WP.V5.Stage1.ActualBoundaryGraph.cap_product_value_uniform_bound P G 1
    (fun _=>1) (fun _=>le_rfl) (fun _=>by norm_num) R hR
  have hKC:∀L,Q L→|KC L|≤M:=by
    intro L hL
    have hh:=hMB (fun _ _=>L) (fun _ _=>hL) xCritical ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩
    rw [actual_cap_product_is_planar_closed P G 1 (fun _=>1) (fun _=>rfl)
      (fun _ _=>L) (fun _ _=>hL.1) _ ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩] at hh
    simp only [Fin.prod_univ_one] at hh
    simpa only [KC,abs_of_nonneg hh.1] using hh.2
  have hprod:=uniformLimit_mul Q b K bc KC hb hK D M hD.le hM.le hbc hKC
  have hpc:∀L,Q L→|bc L*KC L|≤D*M:=by
    intro L hL
    rw [abs_mul]
    exact mul_le_mul (hbc L hL) (hKC L hL) (abs_nonneg _) hD.le
  have hc:Tendsto (fun lam:ℝ=>(lam/(2*Real.pi*(2+lam)))/((2*Real.pi^2)*XR (densityY lam)))
      atTop (𝓝 ((1/(2*Real.pi))/((2*Real.pi^2)*xCritical))):=
    area_cusp_coefficient_tendsto.div (physical_saddle_tendsto_critical.const_mul (2*Real.pi^2)) (by positivity)
  have hu:=uniformLimit_rescale Q (fun lam L=>b lam L*K lam L) (fun L=>bc L*KC L)
    hprod (D*M) (mul_nonneg hD.le hM.le) hpc _ _ hc
  intro eps heps
  filter_upwards [hu eps heps] with lam hlam
  intro L hL
  have hEN:(2*Real.pi*(2+lam))⁻¹*positivePlanarDensity P G lam L=
      ((lam/(2*Real.pi*(2+lam)))/((2*Real.pi^2)*XR (densityY lam)))*(b lam L*K lam L):=by
    dsimp only [b,K,positivePlanarDensity]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hEC:criticalAnnularDensity (G:=G) L=
      ((1/(2*Real.pi))/((2*Real.pi^2)*xCritical))*(bc L*KC L):=by
    dsimp only [bc,KC,criticalAnnularDensity]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hEN,hEC]
  exact hlam L hL

private lemma finite_annular_jacobian_continuous (lam:ℝ)(hlam:0<lam)(R:ℝ)(hR:0≤R):
    ContinuousOn (fun t=>t*positivePlanarDensity P G lam t) (Icc (0:ℝ) R):=by
  have hu:=planar_jacobian_uniform P G (fun m=>m) (fun m=>Nat.floor (lam*(m:ℝ)))
    tendsto_id lam hlam (positive_density_sequence lam hlam.le) R hR
  exact hu.continuousOn (Frequently.of_forall fun m=>
    (planar_jacobian_continuous P m (Nat.floor (lam*(m:ℝ)))).continuousOn)

private lemma annular_jacobian_infinity_uniform (R:ℝ)(hR:0≤R):
    TendstoUniformlyOn
      (fun (lam:ℝ)(t:ℝ)=>t*((2*Real.pi*(2+lam))⁻¹*positivePlanarDensity P G lam t))
      (fun t=>t*criticalAnnularDensity (G:=G) t) atTop (Icc (0:ℝ) R):=by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  have hd:0<eps/(2*(R+1)):=by positivity
  filter_upwards [actual_annular_density_infinity_uniform (G:=G) R hR _ hd] with lam hlam
  intro t ht
  rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg ht.1,abs_sub_comm]
  calc
    _≤R*(eps/(2*(R+1))):=mul_le_mul ht.2 (hlam t ht) (abs_nonneg _) hR
    _<eps:=by
      rw [←mul_div_assoc]
      exact (div_lt_iff₀ (by positivity:0<2*(R+1))).mpr (by nlinarith)

/-- The actual critical annular Jacobian is continuous over the entire
length box, including length zero, as a proved uniform limit. -/
theorem critical_annular_jacobian_continuous (R:ℝ)(hR:0≤R):
    ContinuousOn (fun t=>t*criticalAnnularDensity (G:=G) t) (Icc (0:ℝ) R):=by
  apply (annular_jacobian_infinity_uniform (G:=G) R hR).continuousOn
  apply (eventually_gt_atTop (0:ℝ)).frequently.mono
  intro lam hlam
  have hc:=(finite_annular_jacobian_continuous (G:=G) lam hlam R hR).const_mul
    ((2*Real.pi*(2+lam))⁻¹)
  convert hc using 1
  funext t
  ring

private lemma bounded_weight_integrable (J q:ℝ→ℝ)(R K:ℝ)(hK:0≤K)
    (hJ:ContinuousOn J (Icc (0:ℝ) R))(hq:Measurable q)
    (hb:∀t∈Icc (0:ℝ) R,|q t|≤K):
    IntegrableOn (fun t=>q t*J t) (Icc (0:ℝ) R):=by
  obtain ⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn hJ
  have hm:AEStronglyMeasurable (fun t=>q t*J t) (volume.restrict (Icc (0:ℝ) R)):=by
    simpa only [Pi.mul_def] using hq.aestronglyMeasurable.mul (hJ.aestronglyMeasurable measurableSet_Icc)
  apply Integrable.of_bound hm (K*max B 0)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul (hb t ht) ((hB t ht).trans (le_max_left _ _)) (norm_nonneg _) hK

/-- The literal critical annular integral is genuinely integrable for all
bounded Borel physical weights, including the original U fibres. -/
theorem critical_annular_integrable (R:ℝ)(hR:0≤R)(K:ℝ)(hK:0≤K)
    (q:ℝ→ℝ)(hq:Measurable q)(hb:∀t∈Icc (0:ℝ) R,|q t|≤K):
    IntegrableOn (fun t=>q t*t*criticalAnnularDensity (G:=G) t) (Icc (0:ℝ) R):=by
  simpa only [mul_assoc] using bounded_weight_integrable _ q R K hK
    (critical_annular_jacobian_continuous (G:=G) R hR) hq hb

/-- Genuine annular mean convergence, before every bounded Borel weight
on the entire physical interval. The source area coefficient is used once. -/
theorem actual_annular_integral_infinity_uniform (R:ℝ)(hR:0≤R)(K:ℝ)(hK:0≤K):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in atTop,∀q:ℝ→ℝ,Measurable q→
      (∀t∈Icc (0:ℝ) R,|q t|≤K)→
      |(2*Real.pi*(2+lam))⁻¹*(∫t in Icc (0:ℝ) R,q t*t*positivePlanarDensity P G lam t)-
        ∫t in Icc (0:ℝ) R,q t*t*criticalAnnularDensity (G:=G) t|≤eps:=by
  let mu:Measure ℝ:=volume.restrict (Icc (0:ℝ) R)
  let B:ℝ:=K*mu.real Set.univ
  have hB:0≤B:=by dsimp only [B];positivity
  intro eps heps
  let delta:ℝ:=eps/(B+1)
  have hd:0<delta:=div_pos heps (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (annular_jacobian_infinity_uniform (G:=G) R hR) delta hd,
    eventually_gt_atTop (0:ℝ)] with lam hlam hpos
  intro q hq hqK
  let J:ℝ→ℝ:=fun t=>t*((2*Real.pi*(2+lam))⁻¹*positivePlanarDensity P G lam t)
  let JC:ℝ→ℝ:=fun t=>t*criticalAnnularDensity (G:=G) t
  have hJ:ContinuousOn J (Icc (0:ℝ) R):=by
    have hc:=(finite_annular_jacobian_continuous (G:=G) lam hpos R hR).const_mul
      ((2*Real.pi*(2+lam))⁻¹)
    convert hc using 1
    funext t
    ring
  have hIN:=bounded_weight_integrable J q R K hK hJ hq hqK
  have hIC:=bounded_weight_integrable JC q R K hK (critical_annular_jacobian_continuous (G:=G) R hR) hq hqK
  have hb:∀ᵐt∂mu,‖q t*(J t-JC t)‖≤K*delta:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    have hh:|J t-JC t|≤delta:=by simpa only [J,JC,Real.dist_eq,abs_sub_comm] using (hlam t ht).le
    exact mul_le_mul (hqK t ht) hh (abs_nonneg _) hK
  have hbound:=norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs] at hbound
  have hEN:(2*Real.pi*(2+lam))⁻¹*(∫t in Icc (0:ℝ) R,q t*t*positivePlanarDensity P G lam t)=
      ∫t in Icc (0:ℝ) R,q t*J t:=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t=>by dsimp only [J];ring)
  have hEC:(∫t in Icc (0:ℝ) R,q t*t*criticalAnnularDensity (G:=G) t)=
      ∫t in Icc (0:ℝ) R,q t*JC t:=by
    apply integral_congr_ae
    exact Eventually.of_forall (fun t=>by dsimp only [JC];ring)
  rw [hEN,hEC,←integral_sub hIN hIC]
  have he:(fun t=>q t*J t-q t*JC t)=(fun t=>q t*(J t-JC t)):=by funext t;ring
  rw [he]
  calc
    _≤K*delta*mu.real Set.univ:=hbound
    _=B*delta:=by dsimp only [B];ring
    _≤eps:=by
      dsimp only [delta]
      rw [←mul_div_assoc]
      exact (div_le_iff₀ (by linarith:0<B+1)).mpr (by nlinarith)

/-- Literal parabolic cyclic term, uniformly before all positive orders
and all original unit Borel tests. -/
theorem actual_parabolic_infinity_uniform (R:ℝ):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in atTop,∀j:ℕ,0<j→
      ∀f:WindowTuple R j→ℝ,Measurable f→(∀t,|f t|≤1)→
      |lam/(2*Real.pi*(2+lam))*parabolicWindowFibre R j f-
        (1/(2*Real.pi))*parabolicWindowFibre R j f|≤eps:=by
  obtain ⟨K,hK,hbound⟩:=WP.V5.Local.ParabolicMean.uniform_positive_parabolic_bound R
  intro eps heps
  filter_upwards [Metric.tendsto_nhds.mp area_cusp_coefficient_tendsto (eps/K) (div_pos heps hK)] with lam hlam
  intro j hj f hf htest
  have hh:|lam/(2*Real.pi*(2+lam))-1/(2*Real.pi)|≤eps/K:=by
    simpa only [Real.dist_eq] using hlam.le
  rw [←sub_mul,abs_mul]
  calc
    _≤(eps/K)*K:=mul_le_mul hh (hbound j hj f hf htest) (abs_nonneg _) (by positivity)
    _=eps:=div_mul_cancel₀ eps hK.ne'

/-- Actual critical-parameter three-part factorial functional. This is the
same source root integral and all original finite pattern sums, plus the
literal critical Kxc/Y0 annular density and the original parabolic U. -/
def criticalTotalFunctional (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
  (1/(2*Real.pi))*parabolicWindowFibre R j f.val+
    (∫t in Icc (0:ℝ) R,annularWeight R j f.val t*t*criticalAnnularDensity (G:=G) t)+
    (1/(2*Real.pi))*criticalFullFormula F R hR j hj f

include hF in
/-- First W7 parameter limit for the SAME actual limit family: all
original unit Borel tests converge to the true critical-parameter
functional. This is not a finite-genus-zero sphere prelimit assertion. -/
theorem actual_family_infinity_uniform (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in atTop,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      |WP.V5.FiniteMean.totalLimitFunctional F lam R hR j hj f-
        criticalTotalFunctional F R hR j hj f|≤eps:=by
  obtain ⟨K,hK,hWeights⟩:=all_order_uniform_annular_weights R
  intro eps heps
  have he:0<eps/3:=by positivity
  filter_upwards [actual_nonannular_infinity_uniform W0 S F hF R hR j hj (eps/3) he,
    actual_annular_integral_infinity_uniform (G:=G) R hR K hK.le (eps/3) he,
    actual_parabolic_infinity_uniform R (eps/3) he] with lam hn ha hp
  intro f hf
  have hw:=hWeights j hj f.val f.property.1 hf
  have hp':=hp j hj f.val f.property.1 hf
  have ha':=ha (annularWeight R j f.val) hw.1 (fun t _=>hw.2.2 t)
  have hn':=hn f hf
  unfold WP.V5.FiniteMean.totalLimitFunctional criticalTotalFunctional
  have hh1:=abs_add_le
    (lam/(2*Real.pi*(2+lam))*parabolicWindowFibre R j f.val-
      (1/(2*Real.pi))*parabolicWindowFibre R j f.val)
    ((1/(2*Real.pi*(2+lam)))*(∫t in Icc (0:ℝ) R,annularWeight R j f.val t*t*positivePlanarDensity P G lam t)-
      (∫t in Icc (0:ℝ) R,annularWeight R j f.val t*t*criticalAnnularDensity (G:=G) t))
  have hh2:=abs_add_le
    ((lam/(2*Real.pi*(2+lam))*parabolicWindowFibre R j f.val-
      (1/(2*Real.pi))*parabolicWindowFibre R j f.val)+
      ((1/(2*Real.pi*(2+lam)))*(∫t in Icc (0:ℝ) R,annularWeight R j f.val t*t*positivePlanarDensity P G lam t)-
        (∫t in Icc (0:ℝ) R,annularWeight R j f.val t*t*criticalAnnularDensity (G:=G) t)))
    (lam/(2*Real.pi*(2+lam))*fixedFullFormula F lam R hR j hj f-
      (1/(2*Real.pi))*criticalFullFormula F R hR j hj f)
  have heq:(lam/(2*Real.pi*(2+lam))*parabolicWindowFibre R j f.val+
      (1/(2*Real.pi*(2+lam)))*(∫t in Icc (0:ℝ) R,annularWeight R j f.val t*t*positivePlanarDensity P G lam t)+
      lam/(2*Real.pi*(2+lam))*fixedFullFormula F lam R hR j hj f)-
      ((1/(2*Real.pi))*parabolicWindowFibre R j f.val+
        (∫t in Icc (0:ℝ) R,annularWeight R j f.val t*t*criticalAnnularDensity (G:=G) t)+
        (1/(2*Real.pi))*criticalFullFormula F R hR j hj f)=
    (lam/(2*Real.pi*(2+lam))*parabolicWindowFibre R j f.val-
      (1/(2*Real.pi))*parabolicWindowFibre R j f.val)+
      ((1/(2*Real.pi*(2+lam)))*(∫t in Icc (0:ℝ) R,annularWeight R j f.val t*t*positivePlanarDensity P G lam t)-
        (∫t in Icc (0:ℝ) R,annularWeight R j f.val t*t*criticalAnnularDensity (G:=G) t))+
      (lam/(2*Real.pi*(2+lam))*fixedFullFormula F lam R hR j hj f-
        (1/(2*Real.pi))*criticalFullFormula F R hR j hj f):=by ring
  rw [heq]
  simp only [one_div] at hp' ha' hn' hh1 hh2 ⊢
  linarith

include W0 S in
/-- ONE actual scalar family has the original positive-finite-density WP
mean and both parameter endpoints. Its critical functional uses the same
actual root data. Genus-zero finite-sphere convergence and identification
of a limiting surface law are separate tasks. -/
theorem exists_actual_mean_with_parameter_endpoints:
    ∃L:(∀(_lam R:ℝ)(_hR:0≤R)(j:ℕ)(_hj:0<j),BorelWindowTest R j→ℝ),
      ∃LI:(∀(R:ℝ)(_hR:0≤R)(j:ℕ)(_hj:0<j),BorelWindowTest R j→ℝ),
      (∀(T:MulticurveTopology.{0,v,w,z} G H)(_MI:MirzakhaniIntegration G H T)
        (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m)),Tendsto gs atTop atTop→
        ∀lam:ℝ,0<lam→Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)→
        ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,
        ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
          |prelimitWindowIntegral SB (gs m) (ns m) (hs m) R j f.val-L lam R hR j hj f|≤eps) ∧
      (∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝[>] (0:ℝ),
        ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→|L lam R hR j hj f|<eps) ∧
      ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∀ᶠlam:ℝ in atTop,
        ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→|L lam R hR j hj f-LI R hR j hj f|≤eps := by
  obtain ⟨F0,hRep,hMean⟩:=WP.V5.FiniteMean.exists_actual_source_mean_finite_density_model SB W0 S
  exact ⟨fun lam R hR j hj f=>WP.V5.FiniteMean.totalLimitFunctional F0 lam R hR j hj f,
    fun R hR j hj f=>criticalTotalFunctional F0 R hR j hj f,hMean,
    fun R hR j hj=>WP.V5.Local.PlaneEndpoint.actual_limit_family_plane_endpoint W0 S F0 hRep R hR j hj,
    fun R hR j hj=>actual_family_infinity_uniform W0 S F0 hRep R hR j hj⟩

end WP.V5.Local.SphereFamily
