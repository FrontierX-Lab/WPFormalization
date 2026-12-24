import Papers.WP.Proof.Local.ActualWindowRecords.Enumeration

/-! Equality of the ACTUAL cut catalogue transports its true components,
full native group and NN/signed fibre. No same-image isometry inference or
new fibre-equality premise is used. -/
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
open WP.V5.ActualSignedFibre WP.V5.CutComponentFamily WP.V5.CutSupport
open WP.V5.ActualCutFibre WP.V5.ActualSupportFunctor
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance reindexDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance reindexFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l

/-- The same geometric component in two equal ACTUAL cut complements. -/
def nativeComponentCast (F K:Finset (Classes.Primitive l.group)) (he:F=K) :
    GlobalFactory.Components l.group F≃GlobalFactory.Components l.group K :=
  Equiv.cast (congrArg (GlobalFactory.Components l.group) he)

theorem native_group_at_cast (F K:Finset (Classes.Primitive l.group)) (he:F=K)
    (v:GlobalFactory.Components l.group F) :
    cutSurface (sourceGroup B.surface h) l F (GlobalFactory.lift l.group F v)=
      cutSurface (sourceGroup B.surface h) l K
        (GlobalFactory.lift l.group K (nativeComponentCast B l F K he v)) := by
  subst K
  rfl

variable {k n:ℕ} (kappa:Fin k→Classes.Primitive l.group) (hi:Function.Injective kappa)
  (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
  (beta:Fin n≃ParabolicCuspClass l.group)

/-- The descriptor component is the actual component, not a numerical tag. -/
def geometricComponentIndex
    (v:GlobalFactory.Components l.group (MarkedCut.orderedCut l.group kappa)) :
    Fin (cutData B hc l kappa hi hs hd beta).components :=
  MarkedCut.componentEquiv l.group kappa hi hs hd (source_lift_finite_area B.surface hc l) beta v

theorem componentPoint_at_geometric
    (v:GlobalFactory.Components l.group (MarkedCut.orderedCut l.group kappa)) :
    componentPoint B hc l kappa hi hs hd beta (geometricComponentIndex B hc l kappa hi hs hd beta v)=
      GlobalFactory.lift l.group (MarkedCut.orderedCut l.group kappa) v := by
  unfold componentPoint geometricComponentIndex
  rw [Equiv.symm_apply_apply]

theorem componentGroup_at_geometric
    (v:GlobalFactory.Components l.group (MarkedCut.orderedCut l.group kappa)) :
    componentGroup B hc h l kappa hi hs hd beta (geometricComponentIndex B hc l kappa hi hs hd beta v)=
      cutSurface (sourceGroup B.surface h) l (MarkedCut.orderedCut l.group kappa)
        (GlobalFactory.lift l.group (MarkedCut.orderedCut l.group kappa) v) := by
  unfold componentGroup
  rw [componentPoint_at_geometric]

variable {m:ℕ} (tau:Fin m→Classes.Primitive l.group) (ti:Function.Injective tau)
  (ts:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (tau i)).axis)
    (Ico 0 (Classes.length l.group (tau i))))
  (td:∀i j,i≠j→Disjoint (Classes.trace l.group (tau i)) (Classes.trace l.group (tau j)))
  (he:MarkedCut.orderedCut l.group kappa=MarkedCut.orderedCut l.group tau)
  (v:GlobalFactory.Components l.group (MarkedCut.orderedCut l.group kappa))

/-- Actual effective native groups agree under equality of the genuine
cut catalogue and the actual component transport. All labels may change;
the complete group and its full nonannular support do not. -/
theorem actual_component_group_reindex :
    actualComponentCoreGroup B hc h l kappa hi hs hd beta
      (geometricComponentIndex B hc l kappa hi hs hd beta v)=
    actualComponentCoreGroup B hc h l tau ti ts td beta
      (geometricComponentIndex B hc l tau ti ts td beta
        (nativeComponentCast B l _ _ he v)) := by
  apply Subtype.ext
  change componentGroup B hc h l kappa hi hs hd beta _=componentGroup B hc h l tau ti ts td beta _
  rw [componentGroup_at_geometric,componentGroup_at_geometric]
  exact native_group_at_cast B h l _ _ he v

theorem actual_nn_fibre_reindex (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) :
    actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta
      (geometricComponentIndex B hc l kappa hi hs hd beta v))=
    actualFibre R j f (actualComponentCoreGroup B hc h l tau ti ts td beta
      (geometricComponentIndex B hc l tau ti ts td beta
        (nativeComponentCast B l _ _ he v))) :=
  congrArg (actualFibre R j f) (actual_component_group_reindex B hc h l kappa hi hs hd beta tau ti ts td he v)

/-- Literal original unnormalized signed full-support frame integral.
Equality does not assert integrability merely from a Bochner default. -/
theorem actual_signed_fibre_reindex (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ) :
    signedFibre (actualComponentCoreGroup B hc h l kappa hi hs hd beta
      (geometricComponentIndex B hc l kappa hi hs hd beta v)) R j f=
    signedFibre (actualComponentCoreGroup B hc h l tau ti ts td beta
      (geometricComponentIndex B hc l tau ti ts td beta
        (nativeComponentCast B l _ _ he v))) R j f :=
  congrArg (fun H=>signedFibre H R j f) (actual_component_group_reindex B hc h l kappa hi hs hd beta tau ti ts td he v)

end WP.V5.WindowRecords
