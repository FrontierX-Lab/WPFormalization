import Papers.WP.Proof.Local.FullTwoCarrierPhysical.EmptyMeasurable
import Papers.WP.Proof.Local.FullTwoCarrierPhysical.CuspFibres
import Papers.WP.Proof.Local.TwoCarrierHistogram.Multinomial
import Papers.WP.Proof.Local.TwoCarrierHistogram.Empty
import Papers.WP.Proof.Local.TwoRootKernelUpper.Measurable

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullPairPhysical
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

open WP.V5.Stage1.PairHistogram WP.Critical WP.V5.Stage1.TwoRootSkeleton
open WP.V5.CutEdgeReindex WP.V5.Stage1.FullJointMatching WP.V5.SourceUnbox

include hF in
/-- The printed fixed-histogram exterior kernel is Borel because it is
exactly a genuine feasible original cusp-labelled kernel. -/
theorem measurable_histogram_admissible_kernel {n r k1 k2:ℕ}(g M:ℕ)
    (p:SlotPattern (k1+k2))(e:Fin r≃Fin (Fintype.card p.Edge))
    (h:Fin (Fintype.card (Vertex p)+1)→ℕ)(a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)
    (ha:a.sum (fun _ m=>m)=n)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Measurable (fun x:PositiveLengths r=>histogramAdmissiblePositiveKernel F g M p e h a x
      R S hR hS j k hj hk f q):=by
  obtain ⟨cs,hcs⟩:=exists_original_cusp_labels n (Fintype.card (Vertex p)+1) a ha
  have heq:(fun x:PositiveLengths r=>
      WP.V5.Stage1.JointPositiveKernel.admissiblePositiveKernel F g M p (h,cs) e x R S hR hS j k hj hk f q)=
      fun x:PositiveLengths r=>histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk f q:=by
    funext x
    rw [admissible_kernel_eq_histogram,hcs]
  rw [←heq]
  exact WP.V5.Stage1.PairKernelUpper.measurable_admissible_positive_kernel W0 S0 F hF g M p (h,cs) e
    R S hR hS j k hj hk f q

include hF in
/-- The genuine b=0 printed histogram kernel has the same actual Borel
producer; no missing cusp-count or measurable-family field is introduced. -/
theorem measurable_empty_histogram_kernel {n r k1 k2:ℕ}
    (p:FullSlotPattern (k1+k2))(he:p.blocks=∅)(h0 h1:ℕ)(a:Fin 2→₀ℕ)
    (ha:a.sum (fun _ m=>m)=n)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))(g M:ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Measurable (fun x:PositiveLengths r=>emptyHistogramAdmissibleKernel F p he h0 h1 a e g M x
      R S hR hS j k hj hk f q):=by
  obtain ⟨cs,hcs⟩:=exists_original_cusp_labels n 2 a ha
  have heq:(fun x:PositiveLengths r=>
      WP.V5.Stage1.FullPairAdmissible.emptyAdmissiblePositiveKernel F p he h0 h1 cs e g M x R S hR hS j k hj hk f q)=
      fun x:PositiveLengths r=>emptyHistogramAdmissibleKernel F p he h0 h1 a e g M x R S hR hS j k hj hk f q:=by
    funext x
    rw [empty_admissible_eq_histogram,hcs]
  rw [←heq]
  exact measurable_empty_admissible_kernel W0 S0 F hF p he h0 h1 cs e g M
    R S hR hS j k hj hk f q

end WP.V5.Stage1.FullPairPhysical
