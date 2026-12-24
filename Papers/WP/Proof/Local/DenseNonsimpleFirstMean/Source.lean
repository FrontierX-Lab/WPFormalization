import Papers.WP.Proof.Local.DenseNonsimpleFirstMean.Model
import Papers.WP.Proof.Local.NonsimpleFirstMean.Source

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal Topology
namespace WP.V5.DenseNonsimpleMean
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume WP.V5.OrbitalRankless
open WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.OrbitalTypeBudget
open WP.V5.SourceLabels WP.V5.Stage1.RootedGenus WP.V5.RootRegularity WP.V5.OuterAssembly
open WP.V5.NonsimplePatternMean WP.V5.NonsimpleFiniteMean WP.V5.OrbitalPartition
open WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalAllocation WP.V5.SourceUnbox

open WP.V5.NonsimpleFirstMean WP.V5.Stage1.OrbitalEndpoint
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource Slices M)
 (Top:MulticurveTopology.{u,v,w,z} G H)

include W0 Slices N in
/-- Actual full finite allocation /n converges to the SAME canonical
critical nonsimple functional, with every type and pattern retained. -/
theorem actual_finite_dense_nonsimple_mean
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>finiteNAllocationMean M (gs m) (ns m) f T) atTop
  (𝓝 (criticalNonsimpleFunctional M f T)):=by
 rw [←actual_finite_critical_allocation_eq_omega M W0 Slices N f T B hf]
 exact actual_finite_dense_allocation_mean M W0 Slices N gs ns hg hd f T B hf

include hcA W0 Slices N Top in
/-- The literal actual ambient NS expectation equals its complete
finite allocation in the original 1/n scale. -/
theorem original_nonsimple_probability_n_mean {g n:ℕ}(hg:3≤g)(hn:1≤n)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hNonneg:∀x,0≤f x)
 (hLarge:2*T/Real.pi+2<(g:ℝ)):
 Integrable (fun X=>nonsimpleOrbital (A.model g n X) f T) (wpProbability G g n) ∧
 (∫X,nonsimpleOrbital (A.model g n X) f T/(n:ℝ) ∂wpProbability G g n)=
  finiteNAllocationMean M g n f T:=by
 obtain ⟨hInt,hMean⟩:=original_nonsimple_probability_mean A hcA W0 Slices M N Top
  hg hn T hf.1 hLarge f B hf hNonneg
 refine ⟨hInt,?_⟩
 rw [finiteNAllocationMean_eq M g n (by omega) f T,←hMean,integral_div,integral_div]
 have hgr:(g:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have hnr:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 field_simp

include hcA W0 Slices N Top in
/-- OWN ambient first mean at the dense endpoint, for diverging genus.
No positive-density limit is exchanged with lambda->infinity. Eventual
WP-L1 is proved; this is not random L1 convergence to a constant. -/
theorem original_nonsimple_dense_first_mean
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hNonneg:∀x,0≤f x):
 (∀ᶠm in atTop,Integrable (fun X=>nonsimpleOrbital (A.model (gs m) (ns m) X) f T)
   (wpProbability G (gs m) (ns m))) ∧
 Tendsto (fun m=>∫X,nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ)
   ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (criticalNonsimpleFunctional M f T)):=by
 have hNum:=actual_finite_dense_nonsimple_mean A hcA W0 Slices M N gs ns hg hd f T B hf
 have hR:Tendsto (fun m=>(gs m:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hg
 have hlarge:∀ᶠm in atTop,2*T/Real.pi+2<(gs m:ℝ):=
  hR.eventually (eventually_gt_atTop (2*T/Real.pi+2))
 have hn:∀ᶠm in atTop,1≤ns m:=by
  filter_upwards [hd.eventually (eventually_gt_atTop (0:ℝ))] with m hm
  by_contra h
  have hz:ns m=0:=by omega
  simp only [hz,Nat.cast_zero,zero_div,lt_self_iff_false] at hm
 have hExact:∀ᶠm in atTop,
   Integrable (fun X=>nonsimpleOrbital (A.model (gs m) (ns m) X) f T)
     (wpProbability G (gs m) (ns m)) ∧
   (∫X,nonsimpleOrbital (A.model (gs m) (ns m) X) f T/(ns m:ℝ)
     ∂wpProbability G (gs m) (ns m))=finiteNAllocationMean M (gs m) (ns m) f T:=by
  filter_upwards [hg.eventually_ge_atTop 3,hn,hlarge] with m hgm hnm hlm
  exact original_nonsimple_probability_n_mean A hcA W0 Slices M N Top hgm hnm f T B hf hNonneg hlm
 exact ⟨hExact.mono (fun _ hh=>hh.1),hNum.congr' (hExact.mono (fun _ hh=>hh.2.symm))⟩

end WP.V5.DenseNonsimpleMean
