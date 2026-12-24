import Papers.WP.Proof.Geometry.ActualCollisionCoreEscape.Area
import Papers.WP.Proof.Local.FiniteCutCoreDictionary.NativeCut

noncomputable section
set_option autoImplicit false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CollisionCoreEscape
open Set MeasureTheory WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FirstExteriorArc WP.V5.Local WP.V5.Local.Joint
open WP.V5.Stage1.CoherentLift WP.V5.ActualCutFibre WP.V5.CutCoreDictionary
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (h:DeckRegularity B.surface) (l:SL2Lift (sourceDeck B.surface))
local instance originalEscapeDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance originalEscapeFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l

include hc in
/-- Source-facing strict physical area enlargement on the SAME actual
cut. Both stabilizer/core identities and finite ambient area are produced
INTERNALLY from the original complete surface; no hCore, completion,
area-enlargement, pants classification or recording field is supplied. -/
theorem original_selected_join_area_strict (F:Finset (Classes.Primitive l.group))
    (hs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    {k:ℕ} (z:Fin k→ℍ) (C D:selectedComponents l.group F z) (hCD:C≠D)
    (hp:Pairwise (fun E H:selectedComponents l.group F z=>
      Disjoint (componentClosure l.group F E.val) (componentClosure l.group F H.val))) :
    ∃z0:ℍ,∃_hz0:z0∈cutOpen l.group F,∃z1:ℍ,∃_hz1:z1∈cutOpen l.group F,
      componentClosure l.group F C.val=pieceDomain l.group F z0 ∧
      componentClosure l.group F D.val=pieceDomain l.group F z1 ∧
      OrbitSurface.area l.group (OrbitSurface.projection l.group '' interior (componentClosure l.group F C.val))<
        OrbitSurface.area l.group (OrbitSurface.projection l.group '' interior
          (CoreCover.coreDomain ((cutSurface (sourceGroup B.surface h) l F z0).val.group⊔
            (cutSurface (sourceGroup B.surface h) l F z1).val.group))) := by
  obtain ⟨z0,hz0,hC⟩:=C.val.property
  obtain ⟨z1,hz1,hD⟩:=D.val.property
  have heC:componentClosure l.group F C.val=pieceDomain l.group F z0:=by rw [componentClosure,hC];rfl
  have heD:componentClosure l.group F D.val=pieceDomain l.group F z1:=by rw [componentClosure,hD];rfl
  have hCoreC:=heC.trans (native_core_eq B hc h l F hs hd z0 hz0)
  have hCoreD:=heD.trans (native_core_eq B hc h l F hs hd z1 hz1)
  refine ⟨z0,hz0,z1,hz1,heC,heD,?_⟩
  exact actual_join_core_area_strictly_larger l.group F hs hd z C D hCD hp _ _ hCoreC hCoreD
    (lt_top_iff_ne_top.mpr (source_lift_finite_area B.surface hc l))

end WP.V5.Stage1.CollisionCoreEscape
