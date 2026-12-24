import Papers.WP.Proof.Local.SourceRootLengthSupport.Signed
import Papers.WP.Proof.Local.SourceExcessTypeVanishing.Parallel
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Ratio

/-! The actual generic child law yields a true zero NN product integral for
all excess-complexity components. No arbitrary full-cover area is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.RootLength
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutComponentFamily WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.ExcessTypes
open WP.V5.RawFibre WP.V5.SignedCutIntegral WP.V5.ActualCutFibres WP.V5.ActualSignedFibre
open WP.V5.Local.TupleIntegral WP.V5.Local.CutSlot WP.V5.BoundaryRelabelProposal.Actual
open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation WP.Task2.CoefficientsWindows
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
  (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
  (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
  F g n st L hL R hR j hj f
   ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
    signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
      R j (extendWindowTest f.val))

include hF in
/-- On EVERY finite physical box the SAME original planar root I_f
vanishes a.e. outside the original tuple length budget. A genuine actual
parallel cut and the full FN law supply the result, not a support field. -/
theorem source_planar_long_lengths_ae_zero (a k:ℕ)(st:WP.Stable 0 (a+k))(hk:0<k)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
 (W:ℝ):
 ∀ᵐx:PositiveLengths k ∂positiveLengthMeasure.restrict {x|∀e,x.val e≤W},
  (∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<x.val e)→
   sourceWPIntegral F 0 a k st x.val x.property R hR j hj f=0:=by
 let D:=parallelCut a k
 let sd:=parallel_stable a k st
 let hg:=parallel_parent_stable a k
 let beta:=sourceCuspEquiv W0 (k+2) a hg
 have hLabels:SourceLabelsAgree A hcA beta W0 hg:=sourceCuspEquiv_labels W0 (k+2) a hg
 have h11:((k+2),a)≠(1,1):=by intro h;have:=congrArg Prod.fst h;dsimp at this;omega
 have h20:((k+2),a)≠(2,0):=by intro h;have:=congrArg Prod.fst h;dsimp at this;omega
 have hroot:legitimateRoot D (a+k) (0:Fin 2):=by
  constructor
  · intro e;exact ⟨0,rfl⟩
  · change 2*0+(parallelCut a k).boundaryCount (0:Fin 2)≤a+k+2
    rw [parallel_boundary_root]
    omega
 have hm:∀x:PositiveLengths k,∀i:Fin D.components,i≠(0:Fin 2)→
  G.wpMeasure (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i) univ≠0:=by
  intro x i hi
  fin_cases i
  · exact False.elim (hi rfl)
  · let L:=D.boundaryLengths x.val (1:Fin 2)
    have hL:∀t,0≤L t:=(cutLengthFace D x (1:Fin 2)).nonnegative
    have hst:WP.Stable 3 (D.boundaryCount (1:Fin 2)):=by unfold WP.Stable;omega
    have hn:1≤D.boundaryCount (1:Fin 2):=by
     change 1≤(parallelCut a k).boundaryCount (1:Fin 2)
     rw [parallel_boundary_outer]
     omega
    have hLp:0<wpVolume G 3 (D.boundaryCount (1:Fin 2)) L:=by
     have hV:=actual_cusp_volume_positive P G 3 _ hst hn
     have hB:1≤wpVolume G 3 _ L/cuspVolume G 3 (D.boundaryCount (1:Fin 2)):=
      (geometric_boundary_majorant_nonempty P G 3 _ hst hn L hL).1
     exact hV.trans_le (by simpa only [one_mul] using (le_div_iff₀ hV).mp hB)
    intro hz
    change G.wpMeasure 3 (D.boundaryCount (1:Fin 2)) L univ=0 at hz
    have hn:(G.wpMeasure 3 (D.boundaryCount (1:Fin 2)) L univ).toReal≠0:=ne_of_gt hLp
    exact hn (by rw [hz];rfl)
 have ha:=bad_length_child_signed_WP_integral_ae_zero A hcA W0 S D W beta sd F hF hg hLabels
  h11 h20 (parallel_connected a k hk) (parallel_euler a k hk) (a+k) R hR j hj f (0:Fin 2) hroot hm
 filter_upwards [ha] with x hx
 intro hb
 have st0:WP.Stable (D.genus (0:Fin 2)) (cuspCount D (0:Fin 2)+k):=by
  change WP.Stable 0 (cuspCount (parallelCut a k) (0:Fin 2)+k)
  simpa only [parallel_cusp_root] using st
 have he:=actual_component_WP_integral_eq_source W0 S F hF D (0:Fin 2)
  (parallelLab a k 0) (sd 0) st0
  x.val x.property R hR j hj f
 have hv:sourceWPIntegral F (D.genus (0:Fin 2)) (cuspCount D (0:Fin 2)) k
  st0
  (fun i=>x.val (edgeOf D (0:Fin 2) (parallelLab a k 0) i))
  (fun i=>x.property (edgeOf D (0:Fin 2) (parallelLab a k 0) i)) R hR j hj f=
   sourceWPIntegral F 0 a k st x.val x.property R hR j hj f:=by
    simp only [D,parallel_cusp_root,parallelLab_edge]
    rfl
 exact hv.symm.trans (he.symm.trans (hx hb))


include hF in
/-- Countable exhaustion of actual positive length space: the SAME root
I_f has a.e. support inside the original physical box, globally. -/
theorem source_planar_length_support_ae (a k:ℕ)(st:WP.Stable 0 (a+k))(hk:0<k)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 ∀ᵐx:PositiveLengths k ∂positiveLengthMeasure,
  (∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<x.val e)→
   sourceWPIntegral F 0 a k st x.val x.property R hR j hj f=0:=by
 have hs(m:ℕ):MeasurableSet {x:PositiveLengths k|∀e,x.val e≤(m:ℝ)}:=by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro e
  exact measurableSet_le ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const
 have ha(m:ℕ):∀ᵐx:PositiveLengths k ∂positiveLengthMeasure,
  (∀e,x.val e≤(m:ℝ))→(∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<x.val e)→
   sourceWPIntegral F 0 a k st x.val x.property R hR j hj f=0:=
  (ae_restrict_iff' (hs m)).mp
   (source_planar_long_lengths_ae_zero W0 S F hF a k st hk R hR j hj f (m:ℝ))
 have hall:∀ᵐx:PositiveLengths k ∂positiveLengthMeasure,∀m:ℕ,
  (∀e,x.val e≤(m:ℝ))→(∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<x.val e)→
   sourceWPIntegral F 0 a k st x.val x.property R hR j hj f=0:=ae_all_iff.mpr ha
 filter_upwards [hall] with x hx
 obtain ⟨m,hm⟩:=exists_nat_ge (∑e:Fin k,x.val e)
 apply hx m
 intro e
 exact le_trans (Finset.single_le_sum (fun i _=>(x.property i).le) (Finset.mem_univ e)) hm

end WP.V5.RootLength
