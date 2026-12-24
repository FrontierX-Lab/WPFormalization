import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ConnectedFullLift
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ConnectedRegionSides

/-! A frontier circle whose literal lift closes is an embedded and locally
isolated frontier circle upstairs. Compactness of the original circle
keeps any other sheets out of a chosen injective covering neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped unitInterval
universe u v w

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry

/-- A continuous compact lift over an embedded compact set is locally
isolated in the full inverse image of the original locally isolated set. -/
theorem lifted_compact_range_locally_isolated
    {D : Type u} {E : Type v} {B : Type w} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
    {q : E → B} (hq : Continuous q)
    (hLocalQ : ∀ y, ∃ V : Set E, IsOpen V ∧ y ∈ V ∧ InjOn q V)
    (f : C(D,E)) (g : C(D,B)) (hg : Injective g) (hLift : ∀ d, q (f d) = g d) (S : Set B)
    (hIso : ∀ p ∈ range g, ∃ U : Set B, IsOpen U ∧ p ∈ U ∧ U ∩ S ⊆ range g) :
    ∀ y ∈ range f, ∃ V : Set E, IsOpen V ∧ y ∈ V ∧ V ∩ q ⁻¹' S ⊆ range f := by
  rintro _ ⟨d,rfl⟩
  obtain ⟨V,hV,hy,hInj⟩ := hLocalQ (f d)
  obtain ⟨U,hU,hdU,hUS⟩ := hIso (g d) (mem_range_self _)
  let K : Set D := (f ⁻¹' V)ᶜ
  have hK : IsCompact K := (hV.preimage f.continuous).isClosed_compl.isCompact
  have hc : IsClosed (g '' K) := (hK.image g.continuous).isClosed
  let O := V ∩ q ⁻¹' (U \ g '' K)
  have hO : IsOpen O := hV.inter ((hU.sdiff hc).preimage hq)
  have hdK : g d ∉ g '' K := by
    rintro ⟨c,hc,he⟩
    have hcd := hg he
    exact hc (by rw [hcd]; exact hy)
  refine ⟨O,hO,⟨hy,?_⟩,?_⟩
  · change q (f d) ∈ U \ g '' K
    rw [hLift]
    exact ⟨hdU,hdK⟩
  · rintro y ⟨hyO,hyS⟩
    obtain ⟨c,he⟩ := hUS ⟨hyO.2.1,hyS⟩
    have hcv : f c ∈ V := by
      by_contra hn
      exact hyO.2.2 ⟨c,hn,he⟩
    exact ⟨c,hInj hcv hyO.1 ((hLift c).trans he)⟩

/-- The actual finite catalogue isolates each chosen frontier circle from
all other frontier points near that circle. -/
theorem indexedCircle_locally_isolated {B : Type} [TopologicalSpace B] [T2Space B]
    {F : Set B} {k : ℕ} (e : (Fin k × LoopCircle) ≃ₜ F) (i : Fin k) :
    ∀ p ∈ indexedCircle e i, ∃ O : Set B, IsOpen O ∧ p ∈ O ∧ O ∩ F ⊆ indexedCircle e i := by
  rintro _ ⟨d,rfl⟩
  let A := {j : Fin k // j ≠ i}
  let g : A × LoopCircle → B := fun z => (e (z.1.val,z.2)).val
  have hg : Continuous g := continuous_subtype_val.comp (e.continuous.comp
    (continuous_subtype_val.prodMap continuous_id))
  let C := range g
  have hC : IsClosed C := (isCompact_range hg).isClosed
  have hpC : (e (i,d)).val ∉ C := by
    rintro ⟨⟨j,t⟩,h⟩
    have hEq : (j.val,t) = (i,d) := e.injective (Subtype.ext h)
    exact j.property (congrArg Prod.fst hEq)
  refine ⟨Cᶜ,hC.isOpen_compl,hpC,?_⟩
  rintro x ⟨hxC,hxF⟩
  obtain ⟨⟨j,t⟩,ht⟩ := e.surjective ⟨x,hxF⟩
  have htVal := congrArg Subtype.val ht
  by_cases he : j = i
  · exact ⟨t,he ▸ htVal⟩
  · exact False.elim (hxC ⟨(⟨j,he⟩,t),htVal⟩)

private def loopCircleProjection : C(I,LoopCircle) :=
  ⟨Quot.mk loopCircleEndpoint,continuous_quot_mk⟩

/-- A closed lift of the original once-traversed boundary circle descends
through the exact endpoint quotient. Its projection is still the specified
original embedded circle. -/
theorem exists_embedded_closed_circle_lift
    {E : Type v} {B : Type w} [TopologicalSpace E] [TopologicalSpace B]
    {q : E → B} (hCover : IsCoveringMap q) (f : C(LoopCircle,B))
    (hf : Injective f) (a : E) (ha : f (loopCircleProjection 0) = q a)
    (hClose : hCover.liftPath (f.comp loopCircleProjection) a ha 1 = a) :
    ∃ F : C(LoopCircle,E), Injective F ∧ ∀ t, q (F t) = f t := by
  let L := hCover.liftPath (f.comp loopCircleProjection) a ha
  have hEnd : L 0 = L 1 := (hCover.liftPath_zero _ _ _).trans hClose.symm
  let F : ClosedLoop E := ⟨L,hEnd⟩
  have hP (t : LoopCircle) : q (F.circleMap t) = f t := by
    obtain ⟨s,rfl⟩ := Quot.exists_rep t
    exact congrFun (hCover.liftPath_lifts (f.comp loopCircleProjection) a ha) s
  exact ⟨F.circleMap,fun x y hEq => hf ((hP x).symm.trans ((congrArg q hEq).trans (hP y))),hP⟩

end WP.V5.Stage1.SupportRelativeCandidate
