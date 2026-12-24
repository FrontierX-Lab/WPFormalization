import Papers.WP.Proof.Local.SourceExcessTypeVanishing.Source
import Papers.WP.Proof.Local.OriginalPlanarLimit.Source

/-! The actual generic child law yields a true zero NN product integral for
all excess-complexity components. No arbitrary full-cover area is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.ExcessTypes
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutComponentFamily WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.RawFibre WP.V5.SignedCutIntegral WP.V5.ActualCutFibres WP.V5.ActualSignedFibre
open WP.V5.Local.TupleIntegral WP.V5.Local.CutSlot WP.V5.BoundaryRelabelProposal.Actual
open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation WP.Task2.CoefficientsWindows
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
  (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
  (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
  F g n st L hL R hR j hj f
   ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
    signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
      R j (extendWindowTest f.val))

open WP.V5.PlanarLimit WP.V5.RootRegularity WP.V5.OuterAssembly WP.V5.CutEdgeReindex

/-- The printed k=0 sum over waist slots is empty. No geometric assertion
about an arbitrary closed complete cover is used to obtain this identity. -/
theorem planar_density_zero_order (F:FibreFamily G)(a:ℕ)(st:WP.Stable 0 (a+0))
 (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(x:PositiveLengths 0):
 planarRootDensity F a 0 st lam R hR j hj f x=0:=by
 simp [planarRootDensity]

include hF in
/-- Every excess printed type is genuinely integrable and has zero
integral, since its SAME root I_f is a.e. zero. No Bochner-default argument. -/
theorem planar_excess_type_integrable_zero (a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
 (hHigh:rootCap R j+2<a+k):
 Integrable (fun x:PositiveLengths k=>planarRootDensity F a k st lam R hR j hj f x*∏i,x.val i)
  (orderedLengthMeasure k (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) ∧
 planarTypeIntegral F a k st lam R hR j hj f=0:=by
 have he:(fun x:PositiveLengths k=>planarRootDensity F a k st lam R hR j hj f x*∏i,x.val i)
  =ᵐ[orderedLengthMeasure k (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))] 0:=by
  by_cases hk:0<k
  · have ha:=source_excess_planar_integral_ae_zero W0 S F hF a k st hk R hR j hj f hHigh
     (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
    change ∀ᵐx:PositiveLengths k ∂orderedLengthMeasure k (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
      sourceWPIntegral F 0 a k st x.val x.property R hR j hj f=0 at ha
    filter_upwards [ha] with x hx
    simp only [planarRootDensity,hx,zero_div,zero_mul,Pi.zero_apply]
  · have hk:k=0:=by omega
    subst k
    exact Filter.Eventually.of_forall (fun x=>by simp [planarRootDensity])
 exact ⟨(integrable_zero _ _ _).congr he.symm,by
  unfold planarTypeIntegral
  exact integral_eq_zero_of_ae he⟩

/-- The author's all a/k expression, with original I-hat, P, x, K_x,
1/a!, 1/k! and ONE independent physical-slot Jacobian retained. -/
def printedPlanarFormula (F:FibreFamily G)(lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j):ℝ:=
 ∑'k:ℕ,(k.factorial:ℝ)⁻¹*∑'a:ℕ,if st:WP.Stable 0 (a+k) then
  planarTypeIntegral F a k st lam R hR j hj f else 0

include hF in
/-- The infinite-looking source sum has genuinely finite support. The
cutoff is a proved consequence of actual geometry and FN integration. -/
theorem printed_planar_eq_finite (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 printedPlanarFormula F lam R hR j hj f=planarFiniteFormula F lam R hR j hj f:=by
 let M:=rootCap R j+3
 let q:ℕ→ℕ→ℝ:=fun k a=>if st:WP.Stable 0 (a+k) then
  planarTypeIntegral F a k st lam R hR j hj f else 0
 have hzero:∀k a,rootCap R j+2<a+k→q k a=0:=by
  intro k a hh
  dsimp only [q]
  split_ifs with st
  · exact (planar_excess_type_integrable_zero W0 S F hF a k st lam R hR j hj f hh).2
  · rfl
 have hinner(k:ℕ):(∑'a:ℕ,q k a)=∑a:Fin M,q k a.val:=by
  rw [Fin.sum_univ_eq_sum_range]
  apply tsum_eq_sum
  intro a ha
  apply hzero
  simp only [Finset.mem_range,not_lt] at ha
  dsimp only [M] at ha
  omega
 have houter:(∑'k:ℕ,(k.factorial:ℝ)⁻¹*∑'a:ℕ,q k a)=
  ∑k:Fin M,(k.val.factorial:ℝ)⁻¹*∑a:Fin M,q k.val a.val:=by
  rw [Fin.sum_univ_eq_sum_range (fun k:ℕ=>(k.factorial:ℝ)⁻¹*∑a:Fin M,q k a.val) M]
  calc
   _=∑k∈Finset.range M,(k.factorial:ℝ)⁻¹*∑'a:ℕ,q k a:=by
    apply tsum_eq_sum
    intro k hk
    have hs:(∑'a:ℕ,q k a)=0:=by
     have hqzero:∀a,q k a=0:=by
      intro a
      apply hzero
      simp only [Finset.mem_range,not_lt] at hk
      dsimp only [M] at hk
      omega
     simp only [hqzero,tsum_zero]
    rw [hs,mul_zero]
   _=_:=by apply Finset.sum_congr rfl;intro k _;rw [hinner]
 change (∑'k:ℕ,(k.factorial:ℝ)⁻¹*∑'a:ℕ,q k a)=_
 rw [houter]
 unfold planarFiniteFormula
 apply Finset.sum_congr rfl
 intro k _
 congr 1
 apply Finset.sum_congr rfl
 intro a _
 by_cases hb:a.val+k.val≤rootCap R j+2
 · rw [ite_eq_left hb]
   by_cases hk:0<k.val
   · rw [dite_eq_left hk]
   · have hk0:k.val=0:=by omega
     rw [dite_eq_right hk]
     dsimp only [q]
     split_ifs with st
     · have he:∀x:PositiveLengths k.val,planarRootDensity F a.val k.val st lam R hR j hj f x=0:=by
        intro x
        have hgeneral(kk:ℕ)(hkk:kk=0)(st:WP.Stable 0 (a.val+kk))(x:PositiveLengths kk):
         planarRootDensity F a.val kk st lam R hR j hj f x=0:=by
          subst kk
          exact planar_density_zero_order F a.val st lam R hR j hj f x
        exact hgeneral k.val hk0 st x
       simp only [planarTypeIntegral,he,zero_mul,integral_zero]
     · rfl
 · rw [ite_eq_right hb]
   exact hzero k.val a.val (by omega)


include hF in
/-- Absolute convergence of the FULL printed a/k series follows from
proved finite support, so no default value of a divergent tsum is used. -/
theorem printed_planar_absolute_summable (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 Summable (fun k:ℕ=>(k.factorial:ℝ)⁻¹*∑'a:ℕ,
  |if st:WP.Stable 0 (a+k) then planarTypeIntegral F a k st lam R hR j hj f else 0|) ∧
 ∀k:ℕ,Summable (fun a:ℕ=>
  |if st:WP.Stable 0 (a+k) then planarTypeIntegral F a k st lam R hR j hj f else 0|):=by
 let q:ℕ→ℕ→ℝ:=fun k a=>
  |if st:WP.Stable 0 (a+k) then planarTypeIntegral F a k st lam R hR j hj f else 0|
 have hz:∀k a,rootCap R j+2<a+k→q k a=0:=by
  intro k a hh
  dsimp only [q]
  split_ifs with st
  · rw [(planar_excess_type_integrable_zero W0 S F hF a k st lam R hR j hj f hh).2,abs_zero]
  · exact abs_zero
 constructor
 · apply summable_of_ne_finset_zero (s:=Finset.range (rootCap R j+3))
   intro k hk
   have hq:∀a,q k a=0:=by
    intro a
    apply hz
    simp only [Finset.mem_range,not_lt] at hk
    omega
   change (k.factorial:ℝ)⁻¹*∑'a:ℕ,q k a=0
   simp only [hq,tsum_zero,mul_zero]
 · intro k
   apply summable_of_ne_finset_zero (s:=Finset.range (rootCap R j+3))
   intro a ha
   apply hz
   simp only [Finset.mem_range,not_lt] at ha
   omega

include hF in
/-- ALL printed stable planar types are absolutely integrable on the
original full slot box, including those beyond the geometric cutoff. -/
theorem actual_planar_type_integrable_all (a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam:ℝ)(hlam:0<lam)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j)(hf:∀t,|f.val t|≤1):
 Integrable (fun x:PositiveLengths k=>planarRootDensity F a k st lam R hR j hj f x*∏i,x.val i)
  (orderedLengthMeasure k (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))):=by
 by_cases hk:0<k
 · by_cases hb:a+k≤rootCap R j+2
   · exact actual_planar_type_integrable W0 S F hF R hR j hj k a hk st hb lam hlam f hf
   · exact (planar_excess_type_integrable_zero W0 S F hF a k st lam R hR j hj f (by omega)).1
 · have hk:k=0:=by omega
   subst k
   have he:(fun x:PositiveLengths 0=>planarRootDensity F a 0 st lam R hR j hj f x*∏i,x.val i)=0:=by
    funext x
    simp only [planar_density_zero_order,zero_mul,Pi.zero_apply]
   rw [he]
   exact integrable_zero _ _ _

/-- Literal all-type printed source functional. Original positive order,
physical boundary lengths and signed root I_f/P normalization are unchanged. -/
def printedLimitFunctional (F:FibreFamily G)(lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j):ℝ:=
 (lam/(2*Real.pi*(2+lam)))*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f.val+
 (lam/(2*Real.pi*(2+lam)*(2*Real.pi^2)*WP.XR (WP.densityY lam)))*
  (∫t in Icc 0 R,WP.V5.AnnularMean.annularWeight R j f.val t*t*WP.boundaryFactor (WP.densityY lam) t*
   (WP.Task2.CoefficientsWindows.planarCapSeries P G t (WP.XR (WP.densityY lam))).re)+
 (lam/(2*Real.pi*(2+lam)))*printedPlanarFormula F lam R hR j hj f

include hF in
/-- The exact same actual total functional is the author's printed all-type
formula. Chosen Fricke families occur only through their proved raw identity. -/
theorem total_functional_eq_printed (lam:ℝ)(hlam:0<lam)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 WP.V5.FiniteMean.totalLimitFunctional F lam R hR j hj f=printedLimitFunctional F lam R hR j hj f:=by
 rw [total_functional_eq_printed_finite F lam hlam R hR j hj f]
 unfold printedFiniteLimitFunctional printedLimitFunctional
 rw [printed_planar_eq_finite W0 S F hF]

variable (SB:SourceBundle A hcA)
include W0 S in
/-- ONE actual source family before ALL tests, sequences and finite positive
densities; the original area-normalized WP expectation converges uniformly
over ALL original unit-bounded Borel window tests to the printed formula. -/
theorem exists_actual_printed_mean_model:
 ∃F:FibreFamily G,
 (∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:WP.V5.Local.BorderedWP.MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (WP.V5.Local.BorderedWP.toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
 ∀(T:MulticurveTopology.{0,v,w,z} G H)(_MI:MirzakhaniIntegration G H T)
 (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m)),Filter.Tendsto gs Filter.atTop Filter.atTop→
 ∀lam:ℝ,0<lam→Filter.Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) Filter.atTop (nhds lam)→
 ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,
 ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
 |WP.V5.Local.TupleIntegral.prelimitWindowIntegral SB (gs m) (ns m) (hs m) R j f.val-
   printedLimitFunctional F lam R hR j hj f|≤eps:=by
 obtain ⟨F,hRep,hMean⟩:=WP.V5.FiniteMean.exists_actual_source_mean_finite_density_model SB W0 S
 refine ⟨F,hRep,?_⟩
 intro T MI gs ns hs hg lam hlam hd R hR j hj eps heps
 obtain ⟨N,hN⟩:=hMean T MI gs ns hs hg lam hlam hd R hR j hj eps heps
 refine ⟨N,?_⟩
 intro m hm f hf
 rw [←total_functional_eq_printed W0 S F hRep lam hlam R hR j hj f]
 exact hN m hm f hf

end WP.V5.ExcessTypes
