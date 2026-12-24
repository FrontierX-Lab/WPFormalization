import Papers.WP.Proof.Local.FiniteDensityParameterContinuity.Model
import Papers.WP.Proof.Local.PlaneLimitEndpoint.Mean
import Papers.WP.Proof.Local.ActualFiniteDensityMean.Total

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe v w z
open Set Filter MeasureTheory
open scoped BigOperators Classical Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.FiniteParameter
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

private lemma positive_density_sequence (lam:ℝ)(hlam:0≤lam):
    Tendsto (fun m:ℕ=>(Nat.floor (lam*(m:ℝ)):ℝ)/(m:ℝ)) atTop (𝓝 lam):=by
  simpa only [Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop hlam).comp tendsto_natCast_atTop_atTop

/-- Source graph properties are produced from the original SlotPattern. -/
theorem source_model_parameter_uniform {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
    (W:ℝ)(hW:0≤W)(lam0:ℝ)(h0:0<lam0):
    TendstoUniformlyOn
      (fun (lam:ℝ)(y:PositiveLengths (Fintype.card p.Edge))=>
        fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val)
      (fun y=>fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam0 y.val)
      (𝓝 lam0) (physicalBox (Fintype.card p.Edge) W):=by
  have hRoot:∀i∈({root p}:Finset _),WP.Stable h ((skeleton p).degree i+a):=by
    intro i hi
    have hi':i=root p:=Finset.mem_singleton.mp hi
    subst i
    simpa only [source_root_degree,Nat.add_comm] using st
  have hu:=actual_model_parameter_uniform P G (skeleton p) (skeleton_connected p)
    {root p} (Finset.singleton_nonempty _) (fun _=>h) (fun _=>a) hRoot W hW lam0 h0
  exact (hu.comp Subtype.val).mono (fun y hy e=>⟨(y.property e).le,hy e⟩)

include hF in
/-- The fixed-parameter source integral is genuinely integrable and uniformly
bounded before all original unit Borel tests. -/
theorem actual_pattern_integrable_bound (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(lam0:ℝ)(h0:0<lam0)
    {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))(hBudget:2*h+a+k≤rootCap R j+2):
    ∃B:ℝ,0≤B ∧∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      Integrable (fun y:PositiveLengths (Fintype.card p.Edge)=>
        (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
          wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*
          fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam0 y.val)
        (orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) ∧
      |fixedPatternIntegral F p h a st lam0 R hR j hj f|≤B:=by
  let W:ℝ:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  have hW:0≤W:=by dsimp only [W];positivity
  obtain ⟨C,hC,hBound⟩:=actual_signed_density_error_bound W0 S F hF R hR j hj
  obtain ⟨CK,hCK,hKernel⟩:=bounded_original_fixedModel (G:=G) p h a st (fun m=>m) (fun m=>Nat.floor (lam0*(m:ℝ))) tendsto_id lam0 h0 (positive_density_sequence lam0 h0.le) W hW
  refine ⟨C*1*W^(Fintype.card p.Edge)*CK*(orderedLengthMeasure (Fintype.card p.Edge) W).real Set.univ,
    by positivity,?_⟩
  intro f hf
  exact hBound k p h a st hBudget f 1 zero_le_one hf CK _ hCK
    (measurable_original_fixedModel (G:=G) p h a st (fun m=>m) (fun m=>Nat.floor (lam0*(m:ℝ))) tendsto_id lam0 h0 (positive_density_sequence lam0 h0.le)) hKernel

include hF in
/-- The actual original fixed-pattern integral converges to its actual
fixed-parameter integral uniformly before ALL original unit-bounded Borel tests.
Both integrals are proved integrable, rather than relying on defaults. -/
theorem actual_pattern_parameter_uniform (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(lam0:ℝ)(h0:0<lam0)
    {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))(hBudget:2*h+a+k≤rootCap R j+2):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝 lam0,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      |fixedPatternIntegral F p h a st lam R hR j hj f-
        fixedPatternIntegral F p h a st lam0 R hR j hj f|≤eps:=by
  let W:ℝ:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  let mu:=orderedLengthMeasure (Fintype.card p.Edge) W
  have hW:0≤W:=by dsimp only [W];positivity
  have hu:=source_model_parameter_uniform (G:=G) p h a st W hW lam0 h0
  obtain ⟨C,hC,hBound⟩:=actual_signed_density_error_bound W0 S F hF R hR j hj
  obtain ⟨_BC,_hBC,hIC⟩:=actual_pattern_integrable_bound W0 S F hF R hR j hj lam0 h0 p h a st hBudget
  let B:ℝ:=C*1*W^(Fintype.card p.Edge)*mu.real Set.univ
  have hB:0≤B:=by dsimp only [B];positivity
  intro eps heps
  let delta:ℝ:=eps/(B+1)
  have hd:0<delta:=div_pos heps (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu delta hd,eventually_gt_nhds h0] with lam hlam hpos
  intro f hf
  let K:PositiveLengths (Fintype.card p.Edge)→ℝ:=fun y=>
    fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val
  let KC:PositiveLengths (Fintype.card p.Edge)→ℝ:=fun y=>
    fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam0 y.val
  have hM:Measurable K:=measurable_original_fixedModel (G:=G) p h a st (fun m=>m)
    (fun m=>Nat.floor (lam*(m:ℝ))) tendsto_id lam hpos (positive_density_sequence lam hpos.le)
  have hMC:Measurable KC:=measurable_original_fixedModel (G:=G) p h a st (fun m=>m) (fun m=>Nat.floor (lam0*(m:ℝ))) tendsto_id lam0 h0 (positive_density_sequence lam0 h0.le)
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
    fixedPatternIntegral F p h a st lam0 R hR j hj f|≤
      C*1*W^(Fintype.card p.Edge)*delta*mu.real Set.univ at hh
  have hE:|fixedPatternIntegral F p h a st lam R hR j hj f-
      fixedPatternIntegral F p h a st lam0 R hR j hj f|≤B*delta:=by
    exact hh.trans_eq (by dsimp only [B];ring)
  apply hE.trans
  dsimp only [delta]
  rw [←mul_div_assoc]
  exact (div_le_iff₀ (by linarith:0<B+1)).mpr (by nlinarith)

private def UniformLimit {T:Type*}(lam0:ℝ)(Q:T→Prop)(f:ℝ→T→ℝ)(L:T→ℝ):Prop:=
  ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝 lam0,∀t:T,Q t→|f lam t-L t|≤eps
private lemma uniformLimit_zero {T:Type*}(lam0:ℝ)(Q:T→Prop):
    UniformLimit lam0 Q (fun _ _=>0) (fun _=>0):=by
  intro eps heps
  exact Eventually.of_forall (fun _ _ _=>by simpa using heps.le)
private lemma uniformLimit_const_mul {T:Type*}(lam0:ℝ)(Q:T→Prop)(f:ℝ→T→ℝ)(L:T→ℝ)
    (c:ℝ)(h:UniformLimit lam0 Q f L):UniformLimit lam0 Q (fun lam t=>c*f lam t) (fun t=>c*L t):=by
  intro eps heps
  have hden:0 < |c|+1:=by positivity
  filter_upwards [h (eps/(|c|+1)) (div_pos heps hden)] with lam hlam
  intro t ht
  rw [←mul_sub,abs_mul]
  calc
    _≤|c| *(eps/(|c|+1)):=mul_le_mul_of_nonneg_left (hlam t ht) (abs_nonneg _)
    _≤eps:=by rw [←mul_div_assoc];exact (div_le_iff₀ hden).mpr (by nlinarith)
private lemma uniformLimit_sum {T I:Type*}[Fintype I](lam0:ℝ)(Q:T→Prop)(f:I→ℝ→T→ℝ)(L:I→T→ℝ)
    (h:∀i,UniformLimit lam0 Q (f i) (L i)):
    UniformLimit lam0 Q (fun lam t=>∑i,f i lam t) (fun t=>∑i,L i t):=by
  intro eps heps
  let D:ℝ:=Fintype.card I+1
  have hD:0<D:=by dsimp only [D];positivity
  have hi:∀i,∀ᶠlam:ℝ in 𝓝 lam0,∀t:T,Q t→|f i lam t-L i t|≤eps/D:=
    fun i=>h i _ (div_pos heps hD)
  have hall:∀ᶠlam:ℝ in 𝓝 lam0,∀i∈(Finset.univ:Finset I),∀t:T,Q t→|f i lam t-L i t|≤eps/D:=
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
/-- The complete original finite sum converges to the SAME fixed-parameter sum, uniformly in all original unit Borel tests. -/
theorem actual_full_parameter_uniform (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(lam0:ℝ)(h0:0<lam0):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝 lam0,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      |fixedFullFormula F lam R hR j hj f-fixedFullFormula F lam0 R hR j hj f|≤eps:=by
  let Q:BorelWindowTest R j→Prop:=fun f=>∀t,|f.val t|≤1
  have hAll:UniformLimit lam0 Q (fun lam f=>fixedFullFormula F lam R hR j hj f)
      (fun f=>fixedFullFormula F lam0 R hR j hj f):=by
    unfold fixedFullFormula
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
          exact actual_pattern_parameter_uniform W0 S F hF R hR j hj lam0 h0 (p.exterior hb) h.val a.val st hBudget
        · simp only [dite_eq_right st]
          exact uniformLimit_zero _ _
      · simp only [dite_eq_right hb]
        exact uniformLimit_zero _ _
    · simp only [ite_eq_right hBudget]
      exact uniformLimit_zero _ _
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
/-- A genuine common norm bound for the fixed-parameter full functional before
all original unit tests, proved from the actual integrals and finite sum. -/
theorem actual_full_bounded (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(lam0:ℝ)(h0:0<lam0):
    ∃B:ℝ,0≤B ∧∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      |fixedFullFormula F lam0 R hR j hj f|≤B:=by
  let Q:BorelWindowTest R j→Prop:=fun f=>∀t,|f.val t|≤1
  have hAll:UniformBound Q (fun f=>fixedFullFormula F lam0 R hR j hj f):=by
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
          obtain ⟨B,hB,hbound⟩:=actual_pattern_integrable_bound W0 S F hF R hR j hj lam0 h0
            (p.exterior hb) h.val a.val st hBudget
          exact ⟨B,hB,fun f hf=>(hbound f hf).2⟩
        · simp only [dite_eq_right st]
          exact uniformBound_zero _
      · simp only [dite_eq_right hb]
        exact uniformBound_zero _
    · simp only [ite_eq_right hBudget]
      exact uniformBound_zero _
  exact hAll

private lemma uniformLimit_rescale {T:Type*}(lam0:ℝ)(Q:T→Prop)(f:ℝ→T→ℝ)(L:T→ℝ)
    (hf:UniformLimit lam0 Q f L)(C:ℝ)(hC:0≤C)(hb:∀t:T,Q t→|L t|≤C)
    (cs:ℝ→ℝ)(c:ℝ)(hc:Tendsto cs (𝓝 lam0) (𝓝 c)):
    UniformLimit lam0 Q (fun lam t=>cs lam*f lam t) (fun t=>c*L t):=by
  intro eps heps
  let D:ℝ:=|c|+C+2
  have hD:0<D:=by dsimp only [D];positivity
  let delta:ℝ:=eps/D
  have hd:0<delta:=div_pos heps hD
  have hCoeff:∀ᶠlam:ℝ in 𝓝 lam0,|cs lam-c|≤delta:=by
    filter_upwards [Metric.tendsto_nhds.mp hc delta hd] with lam hlam
    exact (show |cs lam-c|<delta by simpa only [Real.dist_eq] using hlam).le
  have hCB:∀ᶠlam:ℝ in 𝓝 lam0,|cs lam|≤|c|+1:=by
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
/-- The original nonannular physical-area mean is locally uniformly
continuous before ALL unit Borel tests, with the exact area coefficient. -/
theorem actual_nonannular_parameter_uniform (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(lam0:ℝ)(h0:0<lam0):
    ∀eps:ℝ,0<eps→∀ᶠlam:ℝ in 𝓝 lam0,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
      |lam/(2*Real.pi*(2+lam))*fixedFullFormula F lam R hR j hj f-
        lam0/(2*Real.pi*(2+lam0))*fixedFullFormula F lam0 R hR j hj f|≤eps:=by
  obtain ⟨C,hC,hBound⟩:=actual_full_bounded W0 S F hF R hR j hj lam0 h0
  have hc:ContinuousAt (fun lam:ℝ=>lam/(2*Real.pi*(2+lam))) lam0:=by
    apply continuousAt_id.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
    change 2*Real.pi*(2+lam0)≠0
    positivity
  exact uniformLimit_rescale lam0 (fun f:BorelWindowTest R j=>∀t,|f.val t|≤1)
    (fun lam f=>fixedFullFormula F lam R hR j hj f) (fun f=>fixedFullFormula F lam0 R hR j hj f)
    (actual_full_parameter_uniform W0 S F hF R hR j hj lam0 h0) C hC hBound
    (fun lam=>lam/(2*Real.pi*(2+lam))) (lam0/(2*Real.pi*(2+lam0))) hc.tendsto

end WP.V5.Local.FiniteParameter
