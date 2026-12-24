import Papers.WP.Proof.Local.OriginalPlanarLimit.Finite
import Papers.WP.Proof.Local.ActualFiniteDensityMean.Total

/-! The SAME actual finite-positive source mean in printed P/x/K_x
coordinates. Actual signed absolute integrability accompanies the formula. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set Filter MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups BigOperators Topology
namespace WP.V5.PlanarLimit
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.RawFibre WP.V5.FiniteMean WP.V5.CompleteMean WP.V5.OriginalLeadingPattern
open WP.V5.AnnularMean WP.V5.Local.ParabolicMean WP.V5.Stage1.PositivePlanar
open WP.V5.NativeRootBudget WP.V5.RootRegularity WP.V5.GenuineChildCut WP.V5.OuterAssembly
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
/-- Actual signed printed-root integrability is a proved conclusion on
every original allowed type; a default zero Bochner value is not used. -/
theorem actual_planar_type_integrable
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(k a:ℕ)(hk:0<k)(st:WP.Stable 0 (a+k))
 (hBudget:a+k≤rootCap R j+2)(lam:ℝ)(hlam:0<lam)
 (f:BorelWindowTest R j)(hf:∀t,|f.val t|≤1):
 Integrable (fun L:PositiveLengths k=>planarRootDensity F a k st lam R hR j hj f L*∏i,L.val i)
  (orderedLengthMeasure k (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))):=by
 let p:=discretePattern k hk
 have hp:p.pairs=∅:=rfl
 have hb:∀b∈p.blocks,b.card=1:=by
  intro b hb
  obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp hb
  exact Finset.card_singleton i
 have hd:Tendsto (fun m:ℕ=>(Nat.floor (lam*(m:ℝ)):ℝ)/(m:ℝ)) atTop (𝓝 lam):=by
  simpa only [Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop hlam.le).comp tendsto_natCast_atTop_atTop
 have hi:=(original_pattern_signed_uniform W0 S F hF R hR j hj p 0 a st
  (by simpa only [Nat.mul_zero,Nat.zero_add] using hBudget)
  (fun m=>m) (fun m=>Nat.floor (lam*(m:ℝ))) tendsto_id lam hlam hd).1 f hf
 apply (source_slot_integrable_iff p hp _ (fun L=>planarRootDensity F a k st lam R hR j hj f L*∏i,L.val i)).mp
 exact hi.congr (Filter.Eventually.of_forall (fun y=>planar_integrand_comp_eq F p hp hb a st lam hlam R hR j hj f y))

/-- Exact original simple-waist density with the printed lambda/(a_lambda*P*x)
coefficient. Both primitive orientations remain inside the original U. -/
theorem annular_printed_density (lam R:ℝ)(j:ℕ)(f:BorelWindowTest R j):
 (1/(2*Real.pi*(2+lam)))*(∫t in Icc 0 R,annularWeight R j f.val t*t*positivePlanarDensity P G lam t)=
 (lam/(2*Real.pi*(2+lam)*(2*Real.pi^2)*WP.XR (WP.densityY lam)))*
  (∫t in Icc 0 R,annularWeight R j f.val t*t*WP.boundaryFactor (WP.densityY lam) t*
   (WP.Task2.CoefficientsWindows.planarCapSeries P G t (WP.XR (WP.densityY lam))).re):=by
 unfold positivePlanarDensity
 have he:(fun t:ℝ=>annularWeight R j f.val t*t*
  (lam/((2*Real.pi^2)*WP.XR (WP.densityY lam))*WP.boundaryFactor (WP.densityY lam) t*
   (WP.Task2.CoefficientsWindows.planarCapSeries P G t (WP.XR (WP.densityY lam))).re))=
  (fun t=>(lam/((2*Real.pi^2)*WP.XR (WP.densityY lam)))*
   (annularWeight R j f.val t*t*WP.boundaryFactor (WP.densityY lam) t*
    (WP.Task2.CoefficientsWindows.planarCapSeries P G t (WP.XR (WP.densityY lam))).re)):=by
     funext t;ring
 rw [he,integral_const_mul]
 simp only [div_eq_mul_inv,mul_inv_rev]
 ring

def printedFiniteLimitFunctional (F:FibreFamily G)(lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j):ℝ:=
 (lam/(2*Real.pi*(2+lam)))*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f.val+
 (lam/(2*Real.pi*(2+lam)*(2*Real.pi^2)*WP.XR (WP.densityY lam)))*
  (∫t in Icc 0 R,annularWeight R j f.val t*t*WP.boundaryFactor (WP.densityY lam) t*
   (WP.Task2.CoefficientsWindows.planarCapSeries P G t (WP.XR (WP.densityY lam))).re)+
 (lam/(2*Real.pi*(2+lam)))*planarFiniteFormula F lam R hR j hj f

theorem total_functional_eq_printed_finite (F:FibreFamily G)(lam:ℝ)(hlam:0<lam)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 totalLimitFunctional F lam R hR j hj f=printedFiniteLimitFunctional F lam R hR j hj f:=by
 unfold totalLimitFunctional printedFiniteLimitFunctional
 rw [fixed_full_formula_planar F lam hlam,annular_printed_density]

variable (SB:SourceBundle A hc)
include W0 S in
/-- ONE actual F and full original source mean, with the exact finite
printed P formula. No limiting scalar or integrability result is a field. -/
theorem exists_actual_printed_finite_mean_model:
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
 |prelimitWindowIntegral SB (gs m) (ns m) (hs m) R j f.val-printedFiniteLimitFunctional F lam R hR j hj f|≤eps:=by
 obtain ⟨F,hRep,hMean⟩:=exists_actual_source_mean_finite_density_model SB W0 S
 refine ⟨F,hRep,?_⟩
 intro T MI gs ns hs hg lam hlam hd R hR j hj eps heps
 obtain ⟨N,hN⟩:=hMean T MI gs ns hs hg lam hlam hd R hR j hj eps heps
 refine ⟨N,?_⟩
 intro m hm f hf
 rw [←total_functional_eq_printed_finite F lam hlam R hR j hj f]
 exact hN m hm f hf

end WP.V5.PlanarLimit
