import Papers.WP.Proof.Local.TwoCarrierPhysicalTypeEvent.Objects
import Papers.WP.Proof.Local.DisjointSourceWindow.Activity
import Papers.WP.Proof.Local.NativeRootBudget.Nonzero

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PairTypeEvent
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance bareCapDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance bareCapFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))



open WP.V5.Stage1.PhysicalPairCut WP.V5.Stage1.DisjointSourceWindow

variable (h:DeckRegularity B.surface)(roots:Fin 2→Fin (cutData B hc l kappa hi hs hd beta).components)
 (hRoots:Function.Injective roots)
 (hCover:∀e:Fin r,∃b:Fin 2,∃i:Fin 2,(cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=roots i)
 (P Q:SupportingPieceClassics B hc)(YZ:CarrierImage B hc P×CarrierImage B hc Q)
 (hImages:YZ.1.val=childImage B hc l beta kappa hi hs hd (roots 0) ∧
   YZ.2.val=childImage B hc l beta kappa hi hs hd (roots 1))

include hImages hRoots hCover in
/-- Actual source activity gives BOTH root budgets in ANY true covered
cut at the original physical images. The bound is produced from the
actual frame windows, not included in the geometric type predicate. -/
theorem nonzero_physical_root_eligible
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)(q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)
    (hn:physicalProduct B hc h P Q R S j k f q YZ≠0):
    WP.V5.Stage1.PairCutCover.Eligible (cutData B hc l kappa hi hs hd beta) (pairRootCap R S j k) roots:=by
  have he0:=WP.V5.Stage1.CommonCutFibres.actual_child_fibre_eq_original_physical B hc h l beta kappa hi hs hd
    P YZ.1 (roots 0) hImages.1 R j f hf
  have he1:=WP.V5.Stage1.CommonCutFibres.actual_child_fibre_eq_original_physical B hc h l beta kappa hi hs hd
    Q YZ.2 (roots 1) hImages.2 S k q hq
  have hn0:actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta (roots 0))≠0:=by
    intro hz
    apply hn
    rw [physicalProduct,←he0,hz,zero_mul]
  have hn1:actualFibre S k q (actualComponentCoreGroup B hc h l kappa hi hs hd beta (roots 1))≠0:=by
    intro hz
    apply hn
    rw [physicalProduct,←he1,hz,mul_zero]
  have h0:=WP.V5.NativeRootBudget.nonzero_component_type_bound B hc h l kappa hi hs hd beta (roots 0)
    R hR j f hf hn0
  have h1:=WP.V5.NativeRootBudget.nonzero_component_type_bound B hc h l kappa hi hs hd beta (roots 1)
    S hS k q hq hn1
  refine ⟨hRoots,?_,hCover⟩
  intro i
  fin_cases i
  · exact h0.trans (Nat.add_le_add_right (le_max_left _ _) 2)
  · exact h1.trans (Nat.add_le_add_right (le_max_right _ _) 2)

end WP.V5.Stage1.PairTypeEvent
