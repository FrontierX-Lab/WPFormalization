import Papers.WP.Proof.Local.ActualFiniteDensityMean.WPIdentity
import Papers.WP.Proof.Local.ActualCompleteKernelMean.Finite

/-! The actual finite-positive-density source mean. Every term is the
original geometric/statistical object, with the SAME physical area and
ONE actual signed root family. No limiting mean is an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set Filter MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators Topology
namespace WP.V5.FiniteMean
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.AnnularMean WP.V5.Local.ParabolicMean
open WP.V5.Stage1.PositivePlanar WP.V5.CompleteMean WP.V5.NativeRootBudget
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}

/-- The same actual three source components: cusp, simple waist, and the
full original nonannular finite root/genus/cusp/pattern formula. -/
def totalLimitFunctional (F:FibreFamily G)(lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j):ℝ:=
 (lam/(2*Real.pi*(2+lam)))*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f.val+
 (1/(2*Real.pi*(2+lam)))*(∫t in Icc 0 R,annularWeight R j f.val t*t*positivePlanarDensity P G lam t)+
 (lam/(2*Real.pi*(2+lam)))*fixedFullFormula F lam R hR j hj f

private lemma three_sum_error (a b c x y z eps:ℝ)
 (ha:|a-x|≤eps/3)(hb:|b-y|≤eps/3)(hc:|c-z|≤eps/3):
 |(a+b+c)-(x+y+z)|≤eps:=by
 have h1:=abs_add_le (a-x) (b-y)
 have h2:=abs_add_le ((a-x)+(b-y)) (c-z)
 have he:(a+b+c)-(x+y+z)=(a-x)+(b-y)+(c-z):=by ring
 rw [he]
 linarith

variable (SB:SourceBundle A hc)(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

include W0 S in
/-- ONE source scalar family before every sequence/radius/positive order and
ALL unit-bounded Borel tests. The literal original prelimit factorial mean
converges uniformly to that family, when g tends to infinity and n/g tends
to a finite positive density. The actual F is constructed inside the proof;
no desired mean, shape estimate or compatible instance is assumed. -/
theorem exists_actual_source_mean_finite_density_model:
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
 (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m)),Tendsto gs atTop atTop→
 ∀lam:ℝ,0<lam→Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)→
 ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,
 ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
 |prelimitWindowIntegral SB (gs m) (ns m) (hs m) R j f.val-totalLimitFunctional F lam R hR j hj f|≤eps:=by
 obtain ⟨F,hRep,hFormula⟩:=WP.V5.RootFunctional.exists_original_probability_literal_W7 W0 S
 refine ⟨F,hRep,?_⟩
 intro T MI gs ns hs hg lam hlam hd R hR j hj eps heps
 have hNon:∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
  |(∫X:G.Moduli (gs m) (ns m) (fun _=>0),WP.V5.OuterSigned.sourceSigned
   (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X) (SB.regularity (gs m) (ns m) (hs m) X)
   R j (extendWindowTest f.val) ∂wpProbability G (gs m) (ns m))/(ns m:ℝ)-fixedFullFormula F lam R hR j hj f|≤eps:=by
   intro e he
   obtain ⟨N,hN⟩:=original_full_pattern_uniform W0 S F hRep T R hR j hj gs ns hg lam hlam hd e he
   obtain ⟨Ng,hNg⟩:=eventually_atTop.mp (hg.eventually_ge_atTop (rootCap R j+3))
   refine ⟨max N Ng,?_⟩
   intro m hm f hf
   have hLarge:rootCap R j+2<gs m:=by have:=hNg m ((le_max_right N Ng).trans hm);omega
   rw [(hFormula T (gs m) (ns m) (hs m) R hR j hj hLarge f).1]
   exact hN m ((le_max_left N Ng).trans hm) f hf
 have he:0<eps/3:=by positivity
 obtain ⟨Nn,hNn⟩:=nonannular_area_mean_uniform SB gs ns hs hg lam hlam hd R hR j
  (fun f=>fixedFullFormula F lam R hR j hj f) hNon (eps/3) he
 obtain ⟨Ns,hNs⟩:=simple_area_mean_uniform SB W0 S T MI gs ns hs hg lam hlam hd R hR j hj (eps/3) he
 have hp:=uniform_source_parabolic_finite_density SB gs ns hs lam hlam.le hg hd R (eps/3) he
 obtain ⟨Np,hNp⟩:=eventually_atTop.mp hp
 obtain ⟨Ng,hNg⟩:=source_prelimit_three_term SB W0 S T MI
 obtain ⟨Ni,hNi⟩:=eventually_atTop.mp (hg.eventually_ge_atTop Ng)
 refine ⟨max Nn (max Ns (max Np Ni)),?_⟩
 intro m hm f hf
 have hn:Nn ≤ m:=(le_max_left _ _).trans hm
 have hs':Ns ≤ m:=(le_max_left _ _).trans ((le_max_right _ _).trans hm)
 have hp':Np ≤ m:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
 have hi:Ni ≤ m:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
 have hP:|cuspCoefficient (gs m) (ns m)*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f.val-
  (lam/(2*Real.pi*(2+lam)))*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f.val|≤eps/3:=by
   have h:=(hNp m hp' j hj f.val f.property.1 hf).le
   rw [actual_wp_parabolic_integral] at h
   exact h
 have hS:=hNs m hs' f hf
 have hN:=hNn m hn f hf
 rw [hNg (gs m) (hNi m hi) (ns m) (hs m) R hR j hj f.val f.property.1 hf]
 unfold totalLimitFunctional
 exact three_sum_error _ _ _ _ _ _ eps hP hS hN

include W0 S in
/-- Source-facing uniform actual prelimit mean. The detailed model witness
and its classical representation data stay inside this proof. -/
theorem exists_actual_source_mean_finite_density:
 ∃L:∀(_lam R:ℝ)(_hR:0≤R)(j:ℕ)(_hj:0<j),BorelWindowTest R j→ℝ,
 ∀(T:MulticurveTopology.{0,v,w,z} G H)(_MI:MirzakhaniIntegration G H T)
 (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m)),Tendsto gs atTop atTop→
 ∀lam:ℝ,0<lam→Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)→
 ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,
 ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
 |prelimitWindowIntegral SB (gs m) (ns m) (hs m) R j f.val-L lam R hR j hj f|≤eps:=by
 obtain ⟨F,_hRep,hMean⟩:=exists_actual_source_mean_finite_density_model SB W0 S
 exact ⟨fun lam R hR j hj f=>totalLimitFunctional F lam R hR j hj f,hMean⟩

end WP.V5.FiniteMean
