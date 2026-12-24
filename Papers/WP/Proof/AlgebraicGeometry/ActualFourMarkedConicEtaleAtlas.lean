import Papers.WP.Proof.AlgebraicGeometry.ActualSocleConicGlobalLift

/-! Étale atlas for the original stable four-pointed genus-zero moduli problem. -/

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

open WP.Geometry.NonzeroProjectiveLine
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis
local notation "X" => (Polynomial.X : Polynomial ℂ)
variable {e t r : A}


theorem comparison_square (F : StableMarkedCurveFamily SA 0 4)
    (z : Spec (CommRingCat.of (closed e)) ⟶ Patch ℂ) (σ : ℂ →+* A)
    (ht : cut e ≫ parameterPoint σ t = z ≫ emb)
    (m : MarkedFamilyIso (cartesianStableFamily F (cut e)).prestable.projection
      (familyProjection ℂ z) (cartesianStableFamily F (cut e)).prestable.marks (familyMark ℂ z)) :
    IsPullback (m.iso.hom ≫ familyToOriginal ℂ z ≫ inc)
      (pullback.snd F.prestable.projection (cut e)) Q (cut e ≫ parameterPoint σ t) ∧
    ∀ j, OnCut e (pullback.fst F.prestable.projection (cut e))
      (m.iso.hom ≫ familyToOriginal ℂ z ≫ inc) (F.prestable.marks j)
      (parameterPoint σ t ≫ fourSections ℂ j) := by
  let g := F.prestable.projection
  have h : IsPullback m.iso.hom (pullback.snd g (cut e)) (familyProjection ℂ z) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [m.hom_over, Category.comp_id]; rfl⟩
  constructor
  · have hp := h.paste_horiz (total_cart z)
    rwa [Category.id_comp, ← ht] at hp
  intro j
  refine ⟨(cartesianStableFamily F (cut e)).prestable.marks j,
    (cartesianMarks_fst _ _ _ F.prestable.section_eq j).symm, ?_⟩
  change cut e ≫ parameterPoint σ t ≫ fourSections ℂ j = _
  rw [← Category.assoc, ht, ← Category.assoc _ m.iso.hom, m.marks,
    ← Category.assoc (familyMark ℂ z j), familyMark_toOriginal, Category.assoc,
    Category.assoc, ProjectiveMarkedSmoothing.mark_fst]

set_option maxHeartbeats 1800000 in
-- Compare all sections and the relative isomorphism before returning to the original patch.
theorem boundary : BoundaryTest := by
  intro R _ _ a ha hs hm p F z
  dsimp only
  intro hp hn m
  let σ := (Spec.preimage p).hom
  have hσ : Spec.map (CommRingCat.ofHom σ) = p := Spec.map_preimage p
  obtain ⟨t, ht, hc⟩ := parameter_from_closed hm σ z (by rw [hσ]; exact hp) hn
  obtain ⟨hf, hz⟩ := comparison_square F z σ hc m
  let : IsProper F.prestable.projection := F.prestable.proper
  let : Flat F.prestable.projection := F.prestable.flat
  let : LocallyOfFinitePresentation F.prestable.projection := F.prestable.lfp
  obtain ⟨r, v, hr, hv, hw, h⟩ :=
    lift_conic σ ha hs hm ht F.prestable.projection F.prestable.marks F.prestable.section_eq
      (IsPullback.of_hasPullback _ _) hf hz
  obtain ⟨w, h₀, h₁, h₂⟩ := parameter_to_patch hs σ z hc hr
  exact ⟨w, hσ.symm.trans h₂, marked_lift hs F z w h₁ m v
    (by rw [h₀]; exact hv) (by rw [h₀]; exact hw) h⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

/-- The 24 relabelled projective conics give a jointly surjective étale atlas
on the full stable four-pointed genus-zero problem, including the boundary. -/
theorem conicAtlas : ConicAtlas := conicAtlas_iff_boundary.mpr LocalNode.boundary

end WP.AlgebraicGeometry.MarkedCurves.FourChart
