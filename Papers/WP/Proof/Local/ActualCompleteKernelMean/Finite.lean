import Papers.WP.Proof.Local.ActualCompleteKernelMean.Unbox
import Papers.WP.Proof.Local.SourceRootFunctional.Actual

/-! Finite original root types and full source patterns. The actual complete
kernel limit is summed without weakening any test quantifier. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators Topology
namespace WP.V5.CompleteMean
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses WP.V5.SourceLabels WP.V5.GlobalAllocation
open WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit
open WP.V5.RootFunctional WP.V5.NativeRootBudget WP.V5.OuterAssembly WP.V5.SourceUnbox

private def UniformError {T:Type*}(Q:T→Prop)(f:ℕ→T→ℝ)(L:T→ℝ):Prop:=
 ∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,∀t:T,Q t→|f m t-L t|≤eps
private lemma uniformError_zero {T:Type*}(Q:T→Prop):UniformError Q (fun _ _=>0) (fun _=>0):=by
 intro eps heps;exact ⟨0,fun _ _ _ _=>by simpa using heps.le⟩
private lemma uniformError_sum {T I:Type*}[Fintype I](Q:T→Prop)
 (f:I→ℕ→T→ℝ)(L:I→T→ℝ)(h:∀i,UniformError Q (f i) (L i)):
 UniformError Q (fun m t=>∑i,f i m t) (fun t=>∑i,L i t):=by
 intro eps heps
 let D:ℝ:=Fintype.card I+1
 have hD:0<D:=by dsimp [D];positivity
 let delta:=eps/D
 have hd:0<delta:=div_pos heps hD
 have hi:∀i:I,∀ᶠm:ℕ in atTop,∀t:T,Q t→|f i m t-L i t|≤delta:=by
  intro i
  obtain ⟨N,hN⟩:=h i delta hd
  filter_upwards [eventually_ge_atTop N] with m hm
  exact hN m hm
 have hall:∀ᶠm:ℕ in atTop,∀i∈(Finset.univ:Finset I),∀t:T,Q t→|f i m t-L i t|≤delta:=
  (Finset.eventually_all _).mpr (fun i _=>hi i)
 obtain ⟨N,hN⟩:=eventually_atTop.mp hall
 refine ⟨N,?_⟩
 intro m hm t ht
 calc
  abs ((∑i:I,f i m t)-(∑i:I,L i t))=abs (∑i:I,(f i m t-L i t)):=by rw [Finset.sum_sub_distrib]
  _≤∑i:I,abs (f i m t-L i t):=Finset.abs_sum_le_sum_abs _ _
  _≤∑_:I,delta:=Finset.sum_le_sum (fun i _=>hN m hm i (Finset.mem_univ i) t ht)
  _=(Fintype.card I:ℝ)*eps/D:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];dsimp [delta];ring
  _≤eps:=(div_le_iff₀ hD).mpr (by dsimp [D];nlinarith)
private lemma uniformError_const_mul {T:Type*}(Q:T→Prop)(f:ℕ→T→ℝ)(L:T→ℝ)
 (c:ℝ)(h:UniformError Q f L):UniformError Q (fun m t=>c*f m t) (fun t=>c*L t):=by
 intro eps heps
 have hden:0 < (|c|+1):=by positivity
 obtain ⟨N,hN⟩:=h (eps/(|c|+1)) (div_pos heps hden)
 refine ⟨N,?_⟩
 intro m hm t ht
 calc
  abs (c*f m t-c*L t)=abs c*abs (f m t-L t):=by rw [←mul_sub,abs_mul]
  _≤abs c*(eps/(abs c+1)):=mul_le_mul_of_nonneg_left (hN m hm t ht) (abs_nonneg c)
  _=abs c*eps/(abs c+1):=by ring
  _≤eps:=(div_le_iff₀ hden).mpr (by nlinarith)

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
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

def fixedPatternIntegral {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
 ∫y:PositiveLengths (Fintype.card p.Edge),
  (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
   wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*
    fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val
  ∂orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))

def fixedFullFormula (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
 ∑k:Fin (rootCap R j+3),(k.val.factorial:ℝ)⁻¹*
  ∑h:Fin (rootCap R j+3),∑a:Fin (rootCap R j+3),
   if 2*h.val+a.val+k.val≤rootCap R j+2 then
    ∑p:FullSlotPattern k.val,if hb:p.blocks.Nonempty then
     if st:WP.Stable h.val (a.val+k.val) then
      fixedPatternIntegral F (p.exterior hb) h.val a.val st lam R hR j hj f
     else 0
    else 0
   else 0

include hF in
private lemma one_pattern_uniform
 (T:MulticurveTopology.{u,v,w,z} G H)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))(hBudget:2*h+a+k≤rootCap R j+2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)):
 UniformError (fun f:BorelWindowTest R j=>∀t,|f.val t|≤1)
  (fun m f=>literalPatternIntegral (n:=ns m) p F (gs m) h a st R hR j hj f/(ns m:ℝ))
  (fun f=>fixedPatternIntegral F p h a st lam R hR j hj f):=by
 intro eps heps
 obtain ⟨N,hN⟩:=(original_pattern_signed_uniform W0 S F hF R hR j hj p h a st hBudget gs ns hg lam hlam hd).2 eps heps
 obtain ⟨Ng,hNg⟩:=eventually_atTop.mp (hg.eventually_ge_atTop (rootCap R j+3))
 refine ⟨max N Ng,?_⟩
 intro m hm f hf
 have hn:N ≤ m:=(le_max_left N Ng).trans hm
 have hng:Ng ≤ m:=(le_max_right N Ng).trans hm
 have hLarge:rootCap R j+2<gs m:=by have:=hNg m hng;omega
 have hs:WP.Stable (gs m) (ns m):=by unfold WP.Stable;omega
 have hu:=(literal_pattern_integral_unboxed W0 S F hF T (gs m) (ns m) hs R hR j hj hLarge p h a st hBudget f).2
 dsimp only
 rw [hu]
 exact (hN m hn f hf).2

private lemma literalFullFormula_div (g n:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 literalFullFormula F g n R hR j hj f/(n:ℝ)=
 ∑k:Fin (rootCap R j+3),(k.val.factorial:ℝ)⁻¹*
  ∑h:Fin (rootCap R j+3),∑a:Fin (rootCap R j+3),
   if 2*h.val+a.val+k.val≤rootCap R j+2 then
    ∑p:FullSlotPattern k.val,if hb:p.blocks.Nonempty then
     if st:WP.Stable h.val (a.val+k.val) then
      literalPatternIntegral (n:=n) (p.exterior hb) F g h.val a.val st R hR j hj f/(n:ℝ)
     else 0
    else 0
   else 0:=by
 unfold literalFullFormula
 rw [Finset.sum_div]
 apply Finset.sum_congr rfl
 intro k _hk
 rw [mul_div_assoc,Finset.sum_div]
 congr 1
 apply Finset.sum_congr rfl
 intro h _hh
 rw [Finset.sum_div]
 apply Finset.sum_congr rfl
 intro a _ha
 by_cases hBudget:2*h.val+a.val+k.val≤rootCap R j+2
 · simp only [ite_eq_left hBudget]
   rw [Finset.sum_div]
   apply Finset.sum_congr rfl
   intro p _hp
   by_cases hb:p.blocks.Nonempty
   · rw [dite_eq_left hb,dite_eq_left hb]
     by_cases st:WP.Stable h.val (a.val+k.val)
     · rw [dite_eq_left st,dite_eq_left st]
     · simp only [dite_eq_right st,zero_div]
   · simp only [dite_eq_right hb,zero_div]
 · simp only [ite_eq_right hBudget,zero_div]

include hF in
/-- The FULL original finite W7 root/genus/cusp/pattern sum has a genuine
uniform signed mean limit. The original 1/k!, all stable root types and full
Block-p allocation ranges are retained; threshold is before ALL tests. -/
theorem original_full_pattern_uniform
 (T:MulticurveTopology.{u,v,w,z} G H)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)):
 ∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
 |literalFullFormula F (gs m) (ns m) R hR j hj f/(ns m:ℝ)-fixedFullFormula F lam R hR j hj f|≤eps:=by
 have hAll:UniformError (fun f:BorelWindowTest R j=>∀t,|f.val t|≤1)
  (fun m f=>∑k:Fin (rootCap R j+3),(k.val.factorial:ℝ)⁻¹*
   ∑h:Fin (rootCap R j+3),∑a:Fin (rootCap R j+3),
    if 2*h.val+a.val+k.val≤rootCap R j+2 then
     ∑p:FullSlotPattern k.val,if hb:p.blocks.Nonempty then
      if st:WP.Stable h.val (a.val+k.val) then
       literalPatternIntegral (n:=ns m) (p.exterior hb) F (gs m) h.val a.val st R hR j hj f/(ns m:ℝ)
      else 0
     else 0
    else 0)
  (fun f=>fixedFullFormula F lam R hR j hj f):=by
   unfold fixedFullFormula
   apply uniformError_sum
   intro k
   apply uniformError_const_mul
   apply uniformError_sum
   intro h
   apply uniformError_sum
   intro a
   by_cases hBudget:2*h.val+a.val+k.val≤rootCap R j+2
   · simp only [ite_eq_left hBudget]
     apply uniformError_sum
     intro p
     by_cases hb:p.blocks.Nonempty
     · simp only [dite_eq_left hb]
       by_cases st:WP.Stable h.val (a.val+k.val)
       · simp only [dite_eq_left st]
         exact one_pattern_uniform W0 S F hF T R hR j hj (p.exterior hb) h.val a.val st hBudget gs ns hg lam hlam hd
       · simp only [dite_eq_right st]
         exact uniformError_zero _
     · simp only [dite_eq_right hb]
       exact uniformError_zero _
   · simp only [ite_eq_right hBudget]
     exact uniformError_zero _
 intro eps heps
 obtain ⟨N,hN⟩:=hAll eps heps
 refine ⟨N,?_⟩
 intro m hm f hf
 rw [literalFullFormula_div F (gs m) (ns m) R hR j hj f]
 exact hN m hm f hf

include W0 S in
/-- A source-facing uniform mean component: the actual nonannular source
statistic, normal WP probability and ALL original unit-bounded tests. The
same actual root family and its explicit full finite model are constructed
inside the proof before every sequence, radius, order and test. No limit
functional, desired bound, Fricke witness or Borel selector is assumed. -/
theorem exists_original_nonannular_uniform_mean:
 ∃L:∀(_lam R:ℝ)(_hR:0≤R)(j:ℕ)(_hj:0<j),BorelWindowTest R j→ℝ,
 ∀(_T:MulticurveTopology.{u,v,w,z} G H)(gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m)),
 Tendsto gs atTop atTop→∀lam:ℝ,0<lam→
 Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)→
 ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,
 ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
 |(∫X:G.Moduli (gs m) (ns m) (fun _=>0),
    WP.V5.OuterSigned.sourceSigned (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X)
     (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest f.val)
     ∂wpProbability G (gs m) (ns m))/(ns m:ℝ)-L lam R hR j hj f|≤eps:=by
 obtain ⟨F,hRep,hFormula⟩:=WP.V5.RootFunctional.exists_original_probability_literal_W7 W0 S
 refine ⟨fun lam R hR j hj f=>fixedFullFormula F lam R hR j hj f,?_⟩
 intro T gs ns hs hg lam hlam hd R hR j hj eps heps
 obtain ⟨N,hN⟩:=original_full_pattern_uniform W0 S F hRep T R hR j hj gs ns hg lam hlam hd eps heps
 obtain ⟨Ng,hNg⟩:=eventually_atTop.mp (hg.eventually_ge_atTop (rootCap R j+3))
 refine ⟨max N Ng,?_⟩
 intro m hm f hf
 have hn:N ≤ m:=(le_max_left N Ng).trans hm
 have hng:Ng ≤ m:=(le_max_right N Ng).trans hm
 have hLarge:rootCap R j+2<gs m:=by have:=hNg m hng;omega
 rw [(hFormula T (gs m) (ns m) (hs m) R hR j hj hLarge f).1]
 exact hN m hn f hf

end WP.V5.CompleteMean
