import Papers.WP.Proof.Local.CutPairInterior.Crossing
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveLoopMinimum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CutPairInterior
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.IntersectionCandidate

variable (Delta : Subgroup SL(2,ℝ)) [IsCancelSMul Delta ℍ]

/-- Literal normalized original parameter, unchanged on both quotient sides. -/
theorem originalInteriorLoop_map
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis ⊆ cutComponent Delta F z) (t : unitInterval) :
    ambientMap Delta F z
        ((FreeLoops.primitiveLoop (pieceGroup Delta F z) (originalInteriorAxis Delta F z u hu)).map t)=
      (FreeLoops.primitiveLoop Delta u).map t := by
  exact ambientMap_project Delta F z (u.axis ((t:ℝ)*u.period))

/-- Its WHOLE original loop lies in the true component interior. -/
theorem originalInteriorLoop_trace_subset
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis ⊆ cutComponent Delta F z) :
    (FreeLoops.primitiveLoop (pieceGroup Delta F z) (originalInteriorAxis Delta F z u hu)).trace ⊆
      componentOrbitImage Delta F z := by
  rintro _ ⟨t,rfl⟩
  exact ⟨u.axis ((t:ℝ)*u.period),hu (mem_range_self _),rfl⟩

/-- The actual component inclusion maps the ENTIRE native loop onto the
ENTIRE original primitive loop, with no representative or phase choice. -/
theorem originalInteriorLoop_trace_image
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis ⊆ cutComponent Delta F z) :
    ambientMap Delta F z ''
        (FreeLoops.primitiveLoop (pieceGroup Delta F z) (originalInteriorAxis Delta F z u hu)).trace=
      (FreeLoops.primitiveLoop Delta u).trace := by
  change ambientMap Delta F z '' range _=range _
  rw [←range_comp]
  congr 1

/-- Original simplicity passes to this SAME native primitive axis. -/
theorem originalInteriorLoop_simple
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis ⊆ cutComponent Delta F z)
    (hsimple : (FreeLoops.primitiveLoop Delta u).Simple) :
    (FreeLoops.primitiveLoop (pieceGroup Delta F z) (originalInteriorAxis Delta F z u hu)).Simple := by
  intro s hs t ht he
  apply hsimple hs ht
  have hh:=congrArg (ambientMap Delta F z) he
  simpa only [originalInteriorLoop_map] using hh

variable [DiscreteTopology Delta]

/-- The SAME original once-crossing primitive pair really crosses once in
the intrinsic component. The proof uses its genuine open interior inclusion,
not a global ambient metric isometry or an RN-boundary parametrization. -/
theorem originalInteriorLoop_singleCrossing
    (F : Finset (Classes.Primitive Delta)) (z : ℍ)
    (u v : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : range u.axis ⊆ cutComponent Delta F z)
    (hv : range v.axis ⊆ cutComponent Delta F z)
    (h : SingleCrossing (FreeLoops.primitiveLoop Delta u) (FreeLoops.primitiveLoop Delta v)) :
    SingleCrossing
      (FreeLoops.primitiveLoop (pieceGroup Delta F z) (originalInteriorAxis Delta F z u hu))
      (FreeLoops.primitiveLoop (pieceGroup Delta F z) (originalInteriorAxis Delta F z v hv)) := by
  let C := (FreeLoops.primitiveLoop (pieceGroup Delta F z) (originalInteriorAxis Delta F z u hu)).trace
  let D := (FreeLoops.primitiveLoop (pieceGroup Delta F z) (originalInteriorAxis Delta F z v hv)).trace
  have hC : C⊆componentOrbitImage Delta F z:=originalInteriorLoop_trace_subset Delta F z u hu
  have hD : D⊆componentOrbitImage Delta F z:=originalInteriorLoop_trace_subset Delta F z v hv
  have hCi : ambientMap Delta F z '' C=(FreeLoops.primitiveLoop Delta u).trace:=
    originalInteriorLoop_trace_image Delta F z u hu
  have hDi : ambientMap Delta F z '' D=(FreeLoops.primitiveLoop Delta v).trace:=
    originalInteriorLoop_trace_image Delta F z v hv
  obtain ⟨p,hint,hcross⟩:=h
  have hpin : p∈(FreeLoops.primitiveLoop Delta u).trace ∩ (FreeLoops.primitiveLoop Delta v).trace:=
    hint.symm.subset (mem_singleton p)
  obtain ⟨q,hq,heq⟩:=hCi.symm.subset hpin.1
  obtain ⟨r,hr,her⟩:=hDi.symm.subset hpin.2
  have hqr : q=r:=congrArg Subtype.val
    ((component_inclusion_openEmbedding Delta F z).injective
      (show (fun x : componentOrbitImage Delta F z=>ambientMap Delta F z x.val) ⟨q,hC hq⟩=
        (fun x : componentOrbitImage Delta F z=>ambientMap Delta F z x.val) ⟨r,hD hr⟩ from
          heq.trans her.symm))
  have hqD : q∈D:=hqr ▸ hr
  have hint' : ambientMap Delta F z '' C ∩ ambientMap Delta F z '' D={ambientMap Delta F z q}:=by
    rw [hCi,hDi,hint,heq]
  refine ⟨q,singleton_intersection_component_of_images Delta F z C D hC q hq hqD hint',?_⟩
  apply crossAt_component_of_images Delta F z C D hC hD q (hC hq)
  rwa [hCi,hDi,heq]

end WP.V5.Local.CutPairInterior
