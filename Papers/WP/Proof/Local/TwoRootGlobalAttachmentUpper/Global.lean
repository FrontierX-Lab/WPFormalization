import Papers.WP.Proof.Local.TwoRootFiniteModelUpper.Source
import Papers.WP.Proof.Local.TwoRootFiniteAttachmentAggregate.Exact
import Papers.WP.Proof.Local.SourceAttachmentPrinted.Monotone

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology
namespace WP.V5.Stage1.PairGlobalUpper
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

open WP.V5.Stage1.PairFunctional WP.V5.Spectral WP.V5.GenuineChildCut
open WP.V5.Stage1.PairSourceWeight WP.V5.CutEdgeReindex WP.V5.Stage1.PairKernelUpper
open WP.Critical
open WP.V5.Stage1.PairKernelLimit WP.V5.Stage1.PairKernelFold
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PositivePairSource WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.LeadingLimit
open WP.V5.Stage1.GlobalPairWP
open WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.AttachmentPrinted
open WP.V5.Stage1.PairFiniteAttachment
include hF in
/-- Coefficient-one global NN upper bound for the ORIGINAL disjoint pair.
The common physical/type boxes are enlarged only after the genuine
independent-slot change of variables. No mean or variance is a premise. -/
theorem original_disjoint_source_global_attachment_upper
    (T : MulticurveTopology.{u,v,w,z} G H)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (gs ns : ℕ→ℕ) (hs : ∀m,WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdens : Tendsto (fun m=>(ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    ∀eps : ℝ,0<eps→∀ᶠm in atTop,
      ENNReal.ofReal ((cuspVolume G (gs m) (ns m)*(ns m : ℝ)^2)⁻¹)*
        (∫⁻X,originalDisjointPairSum (SB:=SB) A hcA (hs m) R S j k
          (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
          (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X
          ∂G.wpMeasure (gs m) (ns m) (fun _=>0))≤
      (∑'k1,∑'a0,if st : WP.Stable 0 (a0+k1) then
        ∑i : Fin k1,∫⁻L : PositiveLengths k1,
          ENNReal.ofReal (attachmentDensity P G lam a0 L i
            (sourceWPIntegral F 0 a0 k1 st L.val L.property R hR j hj (positiveTest f)))*
            ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure else 0)*
      (∑'k2,∑'a1,if st : WP.Stable 0 (a1+k2) then
        ∑i : Fin k2,∫⁻L : PositiveLengths k2,
          ENNReal.ofReal (attachmentDensity P G lam a1 L i
            (sourceWPIntegral F 0 a1 k2 st L.val L.property S hS k hk (positiveTest q)))*
            ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure else 0)+ENNReal.ofReal eps:=by
  let M:=DisjointSourceWindow.pairRootCap R S j k
  let W:=DisjointSourceWindow.pairCurveWindow R S j k
  have hfinite := finiteModelValue_eq_eligible_attachment_product
    W0 S0 F hF M R S hR hS j k hj hk f q lam hlam W
  have hguard (a d : ℕ) (T : ℝ) (hT : 0 ≤ T) (l : ℕ) (hl : 0 < l)
      (v : BorelWindowTest T l) :
      eligibleAttachmentMass F M a d T hT l hl v lam W ≤
        stableAttachmentMass F a d T hT l hl v lam W := by
    unfold eligibleAttachmentMass
    split_ifs <;> simp
  have hleft := (Finset.sum_le_sum (fun d _ => Finset.sum_le_sum (fun a _ =>
    hguard a d R hR j hj f))).trans (actual_finite_attachments_le_global_types F M lam W R hR j hj f)
  have hright := (Finset.sum_le_sum (fun d _ => Finset.sum_le_sum (fun a _ =>
    hguard a d S hS k hk q))).trans (actual_finite_attachments_le_global_types F M lam W S hS k hk q)
  have hglobal := hfinite.le.trans (mul_le_mul' hleft hright)
  intro eps heps
  filter_upwards [PairModelUpper.original_disjoint_source_finite_model_upper
    W0 S0 F hF T R S hR hS j k hj hk f q gs ns hs hg lam hlam hdens eps heps] with m hm
  exact hm.trans (add_le_add hglobal le_rfl)

end WP.V5.Stage1.PairGlobalUpper
