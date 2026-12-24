import Papers.WP.Proof.Local.FixedGenusAHFirstMean.Allocation
import Papers.WP.Proof.Local.CuspLargeAllocationMean.Source

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal Topology
namespace WP.V5.FixedAHMean
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume WP.V5.OrbitalRankless
open WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.OrbitalTypeBudget
open WP.V5.SourceLabels WP.V5.Stage1.RootedGenus WP.V5.RootRegularity WP.V5.OuterAssembly
open WP.V5.NonsimplePatternMean WP.V5.NonsimpleFiniteMean WP.V5.OrbitalPartition
open WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalAllocation WP.V5.SourceUnbox

open WP.V5.NonsimpleFirstMean WP.V5.Stage1.OrbitalEndpoint WP.V5.DenseNonsimpleMean
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource Slices M)
 (Top:MulticurveTopology.{u,v,w,z} G H)

include W0 Slices N in
/-- Actual full finite allocation /n converges to the SAME canonical
critical nonsimple functional, with every type and pattern retained. -/
theorem actual_finite_fixed_genus_nonsimple_mean
 (g:ℕ)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>finiteNAllocationMean M g m f T) atTop
  (𝓝 (criticalNonsimpleFunctional M f T)):=by
 rw [←actual_finite_critical_allocation_eq_omega M W0 Slices N f T B hf]
 exact actual_finite_fixed_genus_allocation_mean W0 Slices M N g f T B hf

include hcA W0 Slices N Top in
/-- Genuine actual nonsimple first mean at every fixed genus, including
zero. The cusp prefix is derived; no genus-growth or saddle hypothesis occurs. -/
theorem original_nonsimple_fixed_genus_first_mean
 (g:ℕ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hNonneg:∀x,0≤f x):
 (∀ᶠn in atTop,Integrable (fun X=>nonsimpleOrbital (A.model g n X) f T)
   (wpProbability G g n)) ∧
 Tendsto (fun n=>∫X,nonsimpleOrbital (A.model g n X) f T/(n:ℝ)
   ∂wpProbability G g n) atTop (𝓝 (criticalNonsimpleFunctional M f T)):=by
 have hNum:=actual_finite_fixed_genus_nonsimple_mean A hcA W0 Slices M N g f T B hf
 have hExact:∀ᶠn in atTop,
   Integrable (fun X=>nonsimpleOrbital (A.model g n X) f T) (wpProbability G g n) ∧
   (∫X,nonsimpleOrbital (A.model g n X) f T/(n:ℝ) ∂wpProbability G g n)=
     finiteNAllocationMean M g n f T:=by
  filter_upwards [eventually_ge_atTop (⌊2*T/Real.pi⌋₊+3)] with n hn
  exact WP.V5.CuspAllocation.original_nonsimple_probability_n_mean_large_cusp
    A hcA W0 Slices M N Top g n f T B hf hNonneg hn
 exact ⟨hExact.mono (fun _ hh=>hh.1),hNum.congr' (hExact.mono (fun _ hh=>hh.2.symm))⟩

end WP.V5.FixedAHMean
