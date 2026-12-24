import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.Classical
import Papers.WP.Proof.Local.DisjointCarriers.SewnCoreCoordinates
import Papers.WP.Proof.Local.NativeCoreCoordinates.UniverseLift

/-! The measure-preserving boundary relabelling used in the one-waist WP
product keeps the actual bordered child in the same core coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient
open WP.V5.Spectral.QuotientConjugacyProof

universe u v w

private def nativeCoordinatesOfLift {S : QuotientSurface.{0}} {Γ : SurfaceGroup}
    (C : CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} S) Γ) :
    CoreCoordinateRealization S Γ where
  geometry := C.geometry
  core_measurable := C.core_measurable
  coordinate := C.coordinate
  group_eq := C.group_eq
  domain_eq := C.domain_eq
  point := C.point.trans (IntrinsicULift.pointEquiv.{u} S.Point).toEquiv
  point_isometry := by
    let := metricSpaceFromSpecification Γ C.geometry
    exact (IntrinsicULift.pointEquiv.{u} S.Point).isometry_toFun.comp C.point_isometry
  point_projection z hz := congrArg ULift.down (C.point_projection z hz)
  area_preserving := by
    have hDown : MeasurePreserving (ULift.down : ULift.{u} S.Point → S.Point)
        (Measure.map ULift.up S.area) S.area := by
      refine ⟨measurable_down,?_⟩
      rw [Measure.map_map measurable_down measurable_up]
      exact Measure.map_id
    exact hDown.comp C.area_preserving

/-- The same WP relabelling and its inverse transport the same physical
core coordinates in either direction. -/
theorem exists_wp_boundary_relabelling_with_two_sided_native_child_coordinates
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc}
    (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
    (g n : ℕ) (st : Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (σ : Equiv.Perm (Fin n)) :
    ∃ e : G.Moduli g n L ≃ᵐ G.Moduli g n (L ∘ σ),
      MeasurePreserving e (G.wpMeasure g n L) (G.wpMeasure g n (L ∘ σ)) ∧
      (∀ (Q : QuotientSurface.{0})
        (ρ : MarkedRepresentation (W.typeData g n st).referencePeripheral L),
        CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} Q) (markedImage ρ) →
        ∃ τ : MarkedRepresentation (W.typeData g n st).referencePeripheral (L ∘ σ),
          ∃ _ : CoreCoordinateRealization Q (markedImage τ),
            (Slices.typeSource g n st).toOriginal (L ∘ σ) (fun i => hL (σ i)) (toModuli τ) =
              e ((Slices.typeSource g n st).toOriginal L hL (toModuli ρ))) ∧
      (∀ (Q : QuotientSurface.{0})
        (τ : MarkedRepresentation (W.typeData g n st).referencePeripheral (L ∘ σ)),
        CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} Q) (markedImage τ) →
        ∃ ρ : MarkedRepresentation (W.typeData g n st).referencePeripheral L,
          ∃ _ : CoreCoordinateRealization Q (markedImage ρ),
            (Slices.typeSource g n st).toOriginal L hL (toModuli ρ) =
              e.symm ((Slices.typeSource g n st).toOriginal (L ∘ σ) (fun i => hL (σ i)) (toModuli τ))) := by
  obtain ⟨e, hMeasure, hConj⟩ :=
    WP.V5.BoundaryRelabelProposal.Classical.stable_boundary_relabel W Slices g n st L hL σ
  refine ⟨e, hMeasure, ?_, ?_⟩
  · intro Q ρ C
    let s := (Slices.typeSource g n st).toOriginal (L ∘ σ) (fun i => hL (σ i))
    let Y := e ((Slices.typeSource g n st).toOriginal L hL (toModuli ρ))
    obtain ⟨τ, hτ⟩ := Quot.exists_rep (s.symm Y)
    have hY : s (toModuli τ) = Y := (congrArg s hτ).trans (s.apply_symm_apply Y)
    obtain ⟨c, hConjugate⟩ := hConj ρ τ hY.symm
    let Γ := markedImage τ
    let l := classicalLift (Deck Γ) Γ.property.2
    exact ⟨τ, (nativeCoordinatesOfLift C).preconjugate (quotientGeometrySpecification_of_lift Γ l)
      c⁻¹ (conjugate_map_inverse (markedImage ρ) Γ c hConjugate), hY⟩
  · intro Q τ C
    let s := (Slices.typeSource g n st).toOriginal L hL
    let T := (Slices.typeSource g n st).toOriginal (L ∘ σ) (fun i => hL (σ i)) (toModuli τ)
    let Y := e.symm T
    obtain ⟨ρ, hρ⟩ := Quot.exists_rep (s.symm Y)
    have hY : s (toModuli ρ) = Y := (congrArg s hρ).trans (s.apply_symm_apply Y)
    have hMap : e (s (toModuli ρ)) = T := (congrArg e hY).trans (e.apply_symm_apply T)
    obtain ⟨c, hConjugate⟩ := hConj ρ τ hMap
    let Γ := markedImage ρ
    let l := classicalLift (Deck Γ) Γ.property.2
    exact ⟨ρ, (nativeCoordinatesOfLift C).preconjugate
      (quotientGeometrySpecification_of_lift Γ l) c hConjugate, hY⟩

/-- The relabelled WP child has the same physical bordered core as the
original member of the labelled cut fibre. This holds for the same
measure-preserving map on the whole WP slice. -/
theorem exists_wp_boundary_relabelling_with_native_child_coordinates
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc}
    (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
    (g n : ℕ) (st : Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (σ : Equiv.Perm (Fin n)) :
    ∃ e : G.Moduli g n L ≃ᵐ G.Moduli g n (L ∘ σ),
      MeasurePreserving e (G.wpMeasure g n L) (G.wpMeasure g n (L ∘ σ)) ∧
      ∀ (Q : QuotientSurface.{0})
        (ρ : MarkedRepresentation (W.typeData g n st).referencePeripheral L),
        CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} Q) (markedImage ρ) →
        ∃ τ : MarkedRepresentation (W.typeData g n st).referencePeripheral (L ∘ σ),
          ∃ _ : CoreCoordinateRealization Q (markedImage τ),
            (Slices.typeSource g n st).toOriginal (L ∘ σ) (fun i => hL (σ i)) (toModuli τ) =
              e ((Slices.typeSource g n st).toOriginal L hL (toModuli ρ)) := by
  obtain ⟨e,hMeasure,hForward,_⟩ :=
    exists_wp_boundary_relabelling_with_two_sided_native_child_coordinates W Slices g n st L hL σ
  exact ⟨e,hMeasure,hForward⟩

end WP.V5.Stage1.PruningAttachment
