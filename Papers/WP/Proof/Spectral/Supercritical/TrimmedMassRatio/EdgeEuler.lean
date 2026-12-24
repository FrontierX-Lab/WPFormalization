import Papers.WP.Proof.Topology.ActualMarkedCutAreaEuler
import Papers.WP.Proof.RandomGeometry.ShortCurveTopologicalBound

/-! The topological edge budget on the literal finite-area quotient and its
actual marked cut. Cusp labels are constructed from the genuine finite
parabolic conjugacy catalogue, not assumed from a numerical surface type. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.Stage1.TrimmedMassRatio
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.Geometry.HyperbolicCusps
variable (Gamma:Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

/-- Actual stable cut incidence and full physical area/Euler identification
supply a universal budget independent of genus or the cusp/genus density. -/
theorem actual_ordered_cut_edge_euler_bound {k:ℕ}(kappa:Fin k→Classes.Primitive Gamma)
    (hi:Function.Injective kappa)
    (hs:∀e,InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma (kappa e)).axis)
      (Ico 0 (Classes.length Gamma (kappa e))))
    (hd:∀i j,i≠j→Disjoint (Classes.trace Gamma (kappa i)) (Classes.trace Gamma (kappa j)))
    (hf:OrbitSurface.area Gamma univ≠⊤):
    2*k≤3*CompleteFiniteType.negativeEuler Gamma hf:=by
  let :Finite (ParabolicCuspClass Gamma):=finite_parabolicCuspClass Gamma hf
  let :=Fintype.ofFinite (ParabolicCuspClass Gamma)
  let beta:Fin (Fintype.card (ParabolicCuspClass Gamma))≃ParabolicCuspClass Gamma:=(Fintype.equivFin _).symm
  let D:=MarkedCut.cutData Gamma kappa hi hs hd hf beta
  have he:=MarkedCut.cut_euler Gamma kappa hi hs hd hf beta
  have hstable:=MarkedCut.cut_stable Gamma kappa hi hs hd hf beta
  have hbound:=D.edges_add_three_le hstable he
  have hcusp:=MarkedCut.ambient_cusps_eq Gamma hf beta
  have hneg:=(CompleteFiniteType.completeBorderedGeometry Gamma hf).euler_eq
  rw [CompleteFiniteType.completeBorderedGeometry_boundaries_zero,hcusp] at hneg
  change CompleteFiniteType.negativeEuler Gamma hf+2=
    2*(CompleteFiniteType.completeBorderedGeometry Gamma hf).genus+Fintype.card (ParabolicCuspClass Gamma)+0 at hneg
  omega

/-- Every actual finite simple/disjoint primitive set has the same universal
edge/Euler bound. The original finite set is enumerated internally once. -/
theorem actual_finite_cut_edge_euler_bound (F:Finset (Classes.Primitive Gamma))
    (hs:∀c∈F,InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (hf:OrbitSurface.area Gamma univ≠⊤):
    2*F.card≤3*CompleteFiniteType.negativeEuler Gamma hf:=by
  let e:{c:Classes.Primitive Gamma//c∈F}≃Fin F.card:=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe F))
  let kappa:Fin F.card→Classes.Primitive Gamma:=fun i=>(e.symm i).val
  have hi:Function.Injective kappa:=Subtype.val_injective.comp e.symm.injective
  have hs':∀i,InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma (kappa i)).axis)
      (Ico 0 (Classes.length Gamma (kappa i))):=fun i=>hs _ (e.symm i).property
  have hd':∀i j,i≠j→Disjoint (Classes.trace Gamma (kappa i)) (Classes.trace Gamma (kappa j)):=by
    intro i j hij
    exact hd _ (e.symm i).property _ (e.symm j).property (hi.ne hij)
  exact actual_ordered_cut_edge_euler_bound Gamma kappa hi hs' hd' hf

end WP.V5.Stage1.TrimmedMassRatio
