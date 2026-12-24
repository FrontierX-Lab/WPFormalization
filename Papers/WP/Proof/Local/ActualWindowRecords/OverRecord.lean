import Papers.WP.Proof.Local.ActualWindowRecords.NativeReindex

/-! Every original ordered Window over one physical edge catalogue keeps
THE SAME actual complement component and full native fibre. Both loop
germs remain in the actual marked cut; no label or isometry is guessed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.WindowRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WordLines
open WP.V5.Local.SupportConjugation WP.V5.BoundedCodes WP.V5.CarrierRootedCut
open WP.V5.CutComponentFamily WP.V5.CutSupport WP.V5.CutFullSupport WP.V5.ActualSupportFunctor
open WP.V5.ActualSignedFibre WP.V5.NativeRootBudget
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance overDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance overFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l

theorem window_native_cut {r:ℕ} {W:ℝ} (s:Window B r W) :
    MarkedCut.orderedCut l.group (nativeTuple B hc l s)=
      (windowCatalogue B s).image (primitiveEquiv B.surface hc B.curves l) := by
  unfold MarkedCut.orderedCut windowCatalogue nativeTuple
  rw [Finset.image_image]
  rfl

theorem catalogue_native_cut (F:Finset B.curves.Primitive) :
    MarkedCut.orderedCut l.group (nativeEdges B hc l F)=
      F.image (primitiveEquiv B.surface hc B.curves l) := by
  ext c
  constructor
  · intro hcF
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hcF
    exact Finset.mem_image.mpr ⟨finiteCatalogCurve B F i,(F.equivFin.symm i).property,rfl⟩
  · intro hcF
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hcF
    refine Finset.mem_image.mpr ⟨F.equivFin ⟨d,hd⟩,Finset.mem_univ _,?_⟩
    change primitiveEquiv B.surface hc B.curves l (finiteCatalogCurve B F (F.equivFin ⟨d,hd⟩))=_
    rw [finiteCatalogCurve,Equiv.symm_apply_apply]

variable {n r:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (q:StarRecord B hc l beta) {W:ℝ} (s:Window B r W)
  (he:windowCatalogue B s=q.catalogue)
local notation "kp"=>nativeEdges B hc l q.catalogue
local notation "ki"=>nativeEdges_injective B hc l q.catalogue
local notation "ks"=>nativeEdges_simple B hc l q.catalogue q.simple
local notation "kd"=>nativeEdges_disjoint B hc l q.catalogue q.disjoint
local notation "kt"=>nativeTuple B hc l s
local notation "ti"=>nativeTuple_injective B hc l s
local notation "ts"=>nativeTuple_simple B hc l s
local notation "td"=>nativeTuple_disjoint B hc l s

include he in
/-- This is equality of the actual primitive cut sets, not only same image. -/
theorem window_cut_over_record : MarkedCut.orderedCut l.group kp=MarkedCut.orderedCut l.group kt := by
  rw [catalogue_native_cut,window_native_cut,he]

def recordGeometricComponent : GlobalFactory.Components l.group (MarkedCut.orderedCut l.group kp):=
  (MarkedCut.componentEquiv l.group kp ki ks kd (source_lift_finite_area B.surface hc l) beta).symm q.root

/-- Actual original descriptor root lying over the SAME preassigned
physical complement component. This is chosen by actual cut-set transport. -/
def windowRootOverRecord : Fin (descriptor B hc l beta s).components :=
  geometricComponentIndex B hc l kt ti ts td beta
    (nativeComponentCast B l _ _ (window_cut_over_record B hc l beta q s he)
      (recordGeometricComponent B hc l beta q))

theorem actual_window_group_over_record :
    actualComponentCoreGroup B hc h l kt ti ts td beta (windowRootOverRecord B hc l beta q s he)=
      starGroup B hc l beta h q := by
  have htrans:=actual_component_group_reindex B hc h l kp ki ks kd beta kt ti ts td
    (window_cut_over_record B hc l beta q s he) (recordGeometricComponent B hc l beta q)
  have hcroot:geometricComponentIndex B hc l kp ki ks kd beta
      (recordGeometricComponent B hc l beta q)=q.root:=by
    exact (MarkedCut.componentEquiv l.group kp ki ks kd (source_lift_finite_area B.surface hc l) beta).apply_symm_apply q.root
  rw [hcroot] at htrans
  exact htrans.symm.trans (componentCoreGroup_eq_source B hc h l kp ki ks kd beta q.root)

theorem actual_window_nn_over_record (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) :
    actualFibre R j f (actualComponentCoreGroup B hc h l kt ti ts td beta
      (windowRootOverRecord B hc l beta q s he))=starFibre B hc l beta h R j f q :=
  congrArg (actualFibre R j f) (actual_window_group_over_record B hc h l beta q s he)

theorem actual_window_signed_over_record (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ) :
    signedFibre (actualComponentCoreGroup B hc h l kt ti ts td beta
      (windowRootOverRecord B hc l beta q s he)) R j f=
      signedFibre (starGroup B hc l beta h q) R j f :=
  congrArg (fun H=>signedFibre H R j f) (actual_window_group_over_record B hc h l beta q s he)

end WP.V5.WindowRecords
