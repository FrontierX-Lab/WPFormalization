import Papers.WP.Proof.Local.ActualCutFullSupport.Source
import Papers.WP.Proof.Local.HullComponents.Support
import Papers.WP.Proof.Local.DisjointCarriers.CanonicalCarrierInterior
import Papers.WP.Proof.Local.BoundaryWords.FiniteCutCriterion

/-! A genuine one-curve lift hull in a finite cut fills the whole cut
exactly when its original ambient curve has that cut's minimal carrier. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u v
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.AllFaceOrbital

open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.BoundaryWords WP.V5.Local.GraphOrbits
open WP.V5.Local.HullComponents WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveNetwork WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.CarrierSourceExistence WP.V5.CutFullSupport
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z ∈ cutOpen l.group F)
local notation "HF" => source_lift_finite_area B.surface hc l
local notation "S" => finiteCutQuotientSurface l.group HF F hs hd z hz
local notation "P" => originalPiece B hc l F hs hd z hz
local notation "Y" => actualImage B l F z
local notation "D" => interior (S).domain

set_option maxHeartbeats 1000000 in
-- Both directions track the same lift component through the original finite cut.
theorem finiteCut_singleton_hull_iff_minimal
    (γ : B.curves.Primitive) (J : Set (S).Point)
    (hJ : J ⊆ (S).project '' D)
    (hTrace : toAmbient B hc l F hs hd z hz '' J = B.curves.trace γ) :
    (∃ x ∈ D ∩ (S).project ⁻¹' J,
      closedGeodesicHull (connectedComponentIn (D ∩ (S).project ⁻¹' J) x) = (S).domain) ↔
    ¬SimpleTrace B γ ∧ MinimalCarrierImage B γ Y := by
  classical
  let W := B.surface.project ⁻¹' B.curves.trace γ
  have hInside : B.curves.trace γ ⊆ Y := by
    rw [←hTrace,←toAmbient_image_interior B hc l F hs hd z hz]
    exact image_mono hJ
  have hW : W ⊆ B.surface.project ⁻¹' Y := preimage_mono hInside
  have hCut (x : ℍ) (hx : x ∈ D) :
      connectedComponentIn (B.surface.project ⁻¹' Y) x = D := by
    have hD := interior_eq_liftedImage_component B hc l F hs hd z hz
    exact (connectedComponentIn_eq (hD.subset hx)).symm.trans hD.symm
  have hLift : D ∩ (S).project ⁻¹' J = D ∩ W := by
    ext x
    constructor
    · rintro ⟨hx,hm⟩
      refine ⟨hx,?_⟩
      have h : toAmbient B hc l F hs hd z hz ((S).project x) ∈
          ((toAmbient B hc l F hs hd z hz) '' J) := mem_image_of_mem _ hm
      rw [hTrace,toAmbient_project B hc l F hs hd z hz x (interior_subset hx)] at h
      exact h
    · rintro ⟨hx,hm⟩
      have hm' : B.surface.project x ∈ toAmbient B hc l F hs hd z hz '' J := hTrace.symm ▸ hm
      obtain ⟨p,hp,hpx⟩ := hm'
      have he := toAmbient_interior_injective B hc l F hs hd z hz (hJ hp)
        ⟨x,hx,rfl⟩ (hpx.trans (toAmbient_project B hc l F hs hd z hz x (interior_subset hx)).symm)
      refine ⟨hx,?_⟩
      change (S).project x ∈ J
      exact he ▸ hp
  have hCC (x : ℍ) (hx : x ∈ D) (hw : x ∈ W) :
      connectedComponentIn (D ∩ W) x = connectedComponentIn W x := by
    apply subset_antisymm (connectedComponentIn_mono _ inter_subset_right)
    apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hw)
    intro q hq
    exact ⟨(hCut x hx).subset (connectedComponentIn_mono _ hW hq),
      connectedComponentIn_subset _ _ hq⟩
  have hCarrier : carrier B {γ} = B.curves.trace γ := by simp [carrier]
  have hConnect : IsPreconnected (carrier B {γ}) := by
    rw [hCarrier]
    exact WP.Critical.ShortConfiguration.primitive_trace_preconnected B γ
  have hSupport (hγ : ¬SimpleTrace B γ) (x : ℍ) (hx : x ∈ W) :
      B.surface.project '' interior (closedGeodesicHull (connectedComponentIn W x)) =
        canonicalCarrierInterior B γ := by
    let V := actualNonsimpleSupport B hc l γ hγ
    let p : B.surface.project ⁻¹' carrier B {γ} := ⟨x,by rw [hCarrier]; exact hx⟩
    let c : ConnectedComponents (B.surface.project ⁻¹' carrier B {γ}) := p
    have hcmp := carrier_component_eq_componentIn B {γ} c p rfl
    have h := component_hull_eq_support B hc {γ} hConnect V c
    rw [hcmp] at h
    change B.surface.project '' interior (closedGeodesicHull
      (connectedComponentIn (B.surface.project ⁻¹' carrier B {γ}) x)) = _ at h
    rw [hCarrier] at h
    exact h.trans (canonicalCarrierInterior_eq_actual B hc l γ hγ).symm
  rw [hLift]
  constructor
  · rintro ⟨x,⟨hx,hw⟩,hHull⟩
    rw [hCC x hx hw] at hHull
    have hγ : ¬SimpleTrace B γ := by
      intro hSimple
      have hEmpty := WP.V5.Local.AnnularHull.original_simple_hull_interior_empty B hc l
        γ hSimple (connectedComponentIn W x) (connectedComponentIn_subset _ _)
        isPreconnected_connectedComponentIn ⟨x,mem_connectedComponentIn hw⟩
      rw [hHull] at hEmpty
      exact (show (D).Nonempty from ⟨x,hx⟩).ne_empty hEmpty
    have hp := hSupport hγ x hw
    rw [hHull] at hp
    change B.surface.project '' interior (pieceDomain l.group F z) = _ at hp
    rw [pieceDomain_interior_eq_component l.group F z hz] at hp
    refine ⟨hγ,?_⟩
    change MinimalCarrierImage B γ (B.surface.project '' cutComponent l.group F z)
    rw [hp]
    exact canonicalCarrierInterior_minimal B hc l γ hγ
  · rintro ⟨hγ,hMin⟩
    obtain ⟨q,hq⟩ := WP.Critical.ShortConfiguration.primitive_trace_nonempty B γ
    obtain ⟨p,hp,_⟩ := (hTrace.symm ▸ hq : q ∈ toAmbient B hc l F hs hd z hz '' J)
    obtain ⟨x,hx,hxP⟩ := hJ hp
    have hxp : (S).project x ∈ J := hxP.symm ▸ hp
    have hw : x ∈ W := (hLift.subset ⟨hx,hxp⟩).2
    refine ⟨x,⟨hx,hw⟩,?_⟩
    rw [hCC x hx hw]
    have hCan := canonicalCarrierInterior_minimal B hc l γ hγ
    have hEq : canonicalCarrierInterior B γ = Y := by
      apply subset_antisymm
      · rw [←originalPiece_image B hc l F hs hd z hz] at hInside ⊢
        exact hCan.2 P (originalPiece_region B hc l F hs hd z hz)
          (originalPiece_boundary B hc l F hs hd z hz) hInside
      · let Q := actualNonsimpleSupport B hc l γ hγ
        rw [canonicalCarrierInterior_eq_actual B hc l γ hγ]
        exact hMin.2 Q.piece Q.region Q.boundary (Q.contains γ (Finset.mem_singleton_self γ))
    let V := closedGeodesicHull (connectedComponentIn W x)
    have hPr : B.surface.project '' interior V = Y := (hSupport hγ x hw).trans hEq
    obtain ⟨p,hp⟩ := actualImage_nonempty B l F z hz
    obtain ⟨y,hy,_⟩ := (hPr.symm ▸ hp : p ∈ B.surface.project '' interior V)
    have hSubs : V ⊆ (S).domain := WP.V5.Local.CoreCover.hull_minimal _
      (pieceDomain l.group F z) (pieceDomain_closed l.group F z)
      (pieceDomain_geodesicallyConvex l.group F z) fun v hv =>
        interior_subset ((hCut x hx).subset (connectedComponentIn_mono _ hW hv))
    have hyD : y ∈ D := interior_mono hSubs hy
    let p₀ : B.surface.project ⁻¹' carrier B {γ} := ⟨x,by rw [hCarrier]; exact hw⟩
    let c : ConnectedComponents (B.surface.project ⁻¹' carrier B {γ}) := p₀
    have hcmp := carrier_component_eq_componentIn B {γ} c p₀ rfl
    have hV : closedGeodesicHull (liftedCarrierComponent B {γ} c) = V := by
      rw [hcmp]
      change closedGeodesicHull (connectedComponentIn (B.surface.project ⁻¹' carrier B {γ}) x) = V
      rw [hCarrier]
    have h := hull_interior_eq_support_component B hc l {γ} hConnect c y (hV.symm ▸ hy)
    rw [hV,hPr,hCut y hyD] at h
    calc
      V = closure (interior V) := (hull_closure_interior _ ⟨y,hy⟩).symm
      _ = closure D := congrArg closure h.symm
      _ = (S).domain := pieceDomain_closure_interior l.group F z hz

end WP.V5.AllFaceOrbital
