import Papers.WP.Proof.AlgebraicGeometry.ActualConicRelativeClosedIso

/-! A global lift that agrees with the comparison on the closed part is a marked isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

open WP.Geometry WP.Geometry.Prestable WP.Geometry.ThreePatchBase
open WP.Geometry.ProjectiveSmoothingSections

variable {U T : Scheme.{0}} {A : Type} [CommRing A]
local notation "Q" => ProjectiveSmoothing.structureMorphism ℂ
local notation "R₀" => ProjectiveMarkedSmoothing.structureMorphism ℂ
local notation "inc" => ProjectiveMarkedSmoothing.toTotal ℂ
local notation "emb" => ProjectiveMarkedSmoothing.baseEmbedding ℂ
local notation "SA" => Spec (CommRingCat.of A)

/-- Pullback description directly over the polynomial parameter. -/
theorem total_cart (z : T ⟶ Patch ℂ) :
    IsPullback (familyToOriginal ℂ z ≫ inc) (familyProjection ℂ z) Q (z ≫ emb) :=
  (IsPullback.of_hasPullback R₀ z).paste_horiz (IsPullback.of_hasPullback Q emb)

private theorem closed_square (i : T ⟶ SA) (g : U ⟶ SA)
    (z : T ⟶ Patch ℂ) (w : SA ⟶ Patch ℂ) (hw : i ≫ w = z)
    (m : pullback g i ≅ BaseChangedFamily ℂ z)
    (hm : m.hom ≫ familyProjection ℂ z = pullback.snd g i)
    (f : U ⟶ BaseChangedFamily ℂ w) (hf : f ≫ familyProjection ℂ w = g)
    (h : pullback.fst g i ≫ f ≫ familyToOriginal ℂ w ≫ inc =
      m.hom ≫ familyToOriginal ℂ z ≫ inc) :
    IsPullback (pullback.fst g i ≫ f) (pullback.snd g i) (familyProjection ℂ w) i := by
  have he : IsPullback m.hom (pullback.snd g i) (familyProjection ℂ z) (𝟙 T) :=
    IsPullback.of_horiz_isIso ⟨by rw [hm, Category.comp_id]⟩
  have ht := he.paste_horiz (total_cart z)
  rw [Category.id_comp, ← h, ← Category.assoc, ← hw, Category.assoc i] at ht
  apply ht.of_right _ (total_cart w)
  rw [Category.assoc, hf, pullback.condition]

/-- A map to the total scheme extending the conic comparison on the closed
part and respecting all marks yields the required marked isomorphism. -/
theorem marked_lift {e : A} (he : e * e = 0) (F : StableMarkedCurveFamily SA 0 4)
    (z : Spec (CommRingCat.of (A ⧸ Ideal.span {e})) ⟶ Patch ℂ)
    (w : SA ⟶ Patch ℂ) (hw : cut e ≫ w = z)
    (m : MarkedFamilyIso (cartesianStableFamily F (cut e)).prestable.projection
      (familyProjection ℂ z) (cartesianStableFamily F (cut e)).prestable.marks (familyMark ℂ z))
    (a : F.prestable.curve ⟶ ProjectiveSmoothing.totalScheme ℂ)
    (ha : a ≫ Q = F.prestable.projection ≫ w ≫ emb)
    (hs : ∀ j, F.prestable.marks j ≫ a = (w ≫ emb) ≫ fourSections ℂ j)
    (h : pullback.fst F.prestable.projection (cut e) ≫ a =
      m.iso.hom ≫ familyToOriginal ℂ z ≫ inc) :
    Nonempty (MarkedFamilyIso F.prestable.projection (familyProjection ℂ w)
      F.prestable.marks (familyMark ℂ w)) := by
  let g := F.prestable.projection
  let P := total_cart w
  let f := P.lift a g ha
  have hf : f ≫ familyProjection ℂ w = g := P.lift_snd _ _ _
  have hf' : f ≫ familyToOriginal ℂ w ≫ inc = a := P.lift_fst _ _ _
  have hc := closed_square (cut e) g z w hw m.iso m.hom_over f hf (by rw [hf']; exact h)
  have hp : IsProper (f ≫ familyProjection ℂ w) := by rw [hf]; exact F.prestable.proper
  have hq : Flat (f ≫ familyProjection ℂ w) := by rw [hf]; exact F.prestable.flat
  have hl : LocallyOfFinitePresentation (f ≫ familyProjection ℂ w) := by
    rw [hf]
    exact F.prestable.lfp
  have hi : IsIso f := iso_from_closed_square he (by
    rw [hf]
    exact IsPullback.of_hasPullback _ _) hc
  refine ⟨⟨asIso f, hf, ?_⟩⟩
  intro j
  apply P.hom_ext
  · change (F.prestable.marks j ≫ f) ≫ familyToOriginal ℂ w ≫ inc = _
    rw [Category.assoc, hf', hs, ← Category.assoc (familyMark ℂ w j), familyMark_toOriginal,
      Category.assoc, Category.assoc, ProjectiveMarkedSmoothing.mark_fst]
  change (F.prestable.marks j ≫ f) ≫ familyProjection ℂ w = _
  rw [Category.assoc, hf, familyMark_section]
  exact F.prestable.section_eq _

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
