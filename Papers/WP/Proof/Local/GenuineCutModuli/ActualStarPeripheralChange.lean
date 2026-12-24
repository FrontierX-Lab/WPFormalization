import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarPhysicalCover

/-! Transport of the given peripheral labels through the central marking. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.RandomGeometry WP.V5.GenuineChildCut WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z



variable {S : QuotientSurface.{u}} {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L)
    (C : CoreCoordinateRealization S (BorderedWP.markedImage ρ))

theorem star_change_word_class {a b : Deck R.val} (h : pslConjugateOrInverse a b)
    {d : DeckIsometry}
    (hd : SameBoundaryDeckClass S d (C.coordinate * ρ.val.hom a * C.coordinate⁻¹)) :
    SameBoundaryDeckClass S d (C.coordinate * ρ.val.hom b * C.coordinate⁻¹) := by
  obtain ⟨c,hc⟩ := h
  let z := C.coordinate
  let t : S.Γ := ⟨pslToIsometryHom (z * ρ.val.hom c * z⁻¹), by
    rw [C.group_eq]
    exact ⟨_,⟨_,⟨c,rfl⟩,rfl⟩,rfl⟩⟩
  obtain ⟨e,he⟩ := hd
  refine ⟨e * t⁻¹,?_⟩
  rcases hc with rfl|rfl <;> rcases he with he|he
  · left; simp only [he,Subgroup.coe_mul,Subgroup.coe_inv,t,z,map_mul,map_inv]; group
  · right; simp only [he,Subgroup.coe_mul,Subgroup.coe_inv,t,z,map_mul,map_inv]; group
  · right; simp only [he,Subgroup.coe_mul,Subgroup.coe_inv,t,z,map_mul,map_inv]; group
  · left; simp only [he,Subgroup.coe_mul,Subgroup.coe_inv,t,z,map_mul,map_inv]; group

theorem star_change_core_group {Γ Λ : SurfaceGroup} (D : CoreCoordinateRealization S Γ)
    (h : Λ.val.group = Γ.val.group) :
    ∃ E : CoreCoordinateRealization S Λ, E.coordinate = D.coordinate := by
  have he : Λ = Γ := by
    apply Subtype.ext
    rcases Λ with ⟨⟨⟨g,_⟩⟩,_⟩
    rcases Γ with ⟨⟨⟨f,_⟩⟩,_⟩
    change g = f at h
    cases h
    rfl
  subst Λ
  exact ⟨D,rfl⟩

end WP.V5.Stage1.LiteralCutTransplant
