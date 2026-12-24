import Papers.WP.Proof.Local.TwoRootKernelLimit.Physical
import Papers.WP.Proof.Local.TwoRootFunctionalBounds.Uniform

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelLimit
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
include hF in
/-- Genuine common control of the actual root I_f/V before ALL fixed
root types and full physical boxes. Zero-volume quotients are included;
there is no root-volume-positive or bound result premise. -/
theorem uniform_actual_source_ratio_bound (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (B : ℕ) (W : ℝ) (hW : 0≤W) :
    ∃C : ℝ,0≤C ∧ ∀(h a k : ℕ)(st : WP.Stable h (a+k)),2*h+a+k≤B→
      ∀(x : Fin k→ℝ)(hx : ∀i,0<x i),(∀i,x i≤W)→
      ∀(f : BorelWindowTest R j)(K : ℝ),0≤K→(∀t,|f.val t|≤K)→
        |sourceWPIntegral F h a k st x hx R hR j hj f /
          wpVolume G h (a+k) (carrierBoundaryLengths a x)|≤C*K:=by
  obtain ⟨C,hC,hBound⟩:=uniform_capped_signed_WP_integral_bound R hR j B W hW
  refine ⟨C,hC,?_⟩
  intro h a k st hCap x hx hxW f K hK hfK
  have hL : ∀i,0≤carrierBoundaryLengths a x i:=carrier_lengths_nonnegative a x hx
  have hLW : ∀i,carrierBoundaryLengths a x i≤W:=by
    intro i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [carrierBoundaryLengths,Fin.append_left] using hW
    · simpa only [carrierBoundaryLengths,Fin.append_right] using hxW i
  have hb:=(hBound P G H A hcA SB h (a+k) st (W0.typeData h (a+k) st)
    (S0.typeSource h (a+k) st) (by omega) (carrierBoundaryLengths a x) hL hLW f K hK hfK).2
  have he:=sourceWPIntegral_eq_original W0 S0 F hF h a k st x hx R hR j hj f
  have hI : |sourceWPIntegral F h a k st x hx R hR j hj f|≤
      C*K*wpVolume G h (a+k) (carrierBoundaryLengths a x):=by
    rw [he]
    exact hb
  have hvn : 0≤wpVolume G h (a+k) (carrierBoundaryLengths a x):=ENNReal.toReal_nonneg
  by_cases hv : wpVolume G h (a+k) (carrierBoundaryLengths a x)=0
  · rw [hv,div_zero,abs_zero]
    exact mul_nonneg hC hK
  · have hvp : 0<wpVolume G h (a+k) (carrierBoundaryLengths a x):=
      lt_of_le_of_ne hvn (Ne.symm hv)
    rw [abs_div,abs_of_pos hvp]
    exact (div_le_iff₀ hvp).mpr hI

include hF in
/-- The TWO actual signed source ratios on the same physical edge vector
are Borel. Numerator uses the original source-integral producer; the
normal denominator is the exact existing boundary-volume polynomial. -/
theorem measurable_joint_source_ratio_product {r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))
    (h0 a0 h1 a1 : ℕ) (st0 : WP.Stable h0 (a0+k1)) (st1 : WP.Stable h1 (a1+k2))
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    Measurable (fun x : PositiveLengths r=>
      (sourceWPIntegral F h0 a0 k1 st0
        (firstSourceLengths p (positiveLengthEquiv e.symm x)).val
        (firstSourceLengths p (positiveLengthEquiv e.symm x)).property R hR j hj f /
        wpVolume G h0 (a0+k1) (carrierBoundaryLengths a0
          (firstSourceLengths p (positiveLengthEquiv e.symm x)).val))*
      (sourceWPIntegral F h1 a1 k2 st1
        (secondSourceLengths p (positiveLengthEquiv e.symm x)).val
        (secondSourceLengths p (positiveLengthEquiv e.symm x)).property S hS k hk q /
        wpVolume G h1 (a1+k2) (carrierBoundaryLengths a1
          (secondSourceLengths p (positiveLengthEquiv e.symm x)).val))):=by
  have hV (h a k : ℕ) (st : WP.Stable h (a+k)) :
      Measurable (fun x : PositiveLengths k=>wpVolume G h (a+k) (carrierBoundaryLengths a x.val)):=by
    have hp : Measurable (WP.boundaryVolumeModel P h (a+k)):=by
      unfold WP.boundaryVolumeModel
      fun_prop
    have hL : Measurable (fun x : PositiveLengths k=>carrierBoundaryLengths a x.val):=
      (WP.V5.RootRegularity.measurable_carrierFace a k).subtype_coe
    have hm:=hp.comp hL
    convert hm using 1
    funext x
    exact WP.Geometry.wpVolume_eq_boundaryVolumeModel P G h (a+k) _ st
      (carrier_lengths_nonnegative a x.val x.property)
  have hL:=measurable_pair_source_vectors p e
  have h0:=((WP.V5.RootRegularity.measurable_sourceWPIntegral W0 S0 F hF h0 a0 k1 st0
    R hR j hj f).div (hV h0 a0 k1 st0)).comp hL.1
  have h1:=((WP.V5.RootRegularity.measurable_sourceWPIntegral W0 S0 F hF h1 a1 k2 st1
    S hS k hk q).div (hV h1 a1 k2 st1)).comp hL.2
  exact h0.mul h1

end WP.V5.Stage1.PairKernelLimit
