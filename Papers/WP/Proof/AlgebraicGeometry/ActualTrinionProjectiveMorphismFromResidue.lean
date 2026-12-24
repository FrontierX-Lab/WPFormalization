import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkResidueSectionRatios
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionMarkedProjectiveMorphism

/-! The genuine original three-marked projective map from the actual
closed-fibre complementary section and the actual section lift. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

private theorem actualMarkFrame {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
    (i j : Fin n) (h : i ≠ j) :
    IsIso (pull (F.prestable.marks i) (actualSingleMarkDivisorSection F j)) := by
  let : IsIso ((Scheme.Modules.pullback (F.prestable.marks i)).map
      (actualSingleMarkDivisorSection F j)) :=
    actualSingleMarkDivisorSection_pullback_isIso_off_range F j (F.prestable.marks i)
      (F.prestable.disjoint h)
  dsimp only [actualMarkedLinePullSection]
  infer_instance

variable {R : Type} [CommRing R] [IsLocalRing R]
private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

variable (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3)
private abbrev G := cartesianStableFamily F (r (R := R))
private abbrev X := F.prestable.curve
private abbrev Y := (G F).prestable.curve
private abbrev q := F.prestable.projection
private abbrev p := (G F).prestable.projection
private abbrev f := pullback.fst (q F) (r (R := R))
private abbrev H := IsPullback.of_hasPullback (q F) (r (R := R))
private abbrev σ := F.prestable.marks
private abbrev τ := (G F).prestable.marks
private abbrev M := actualSingleMarkDivisorLine F 2
private abbrev N := actualSingleMarkDivisorLine (G F) 2
private abbrev t₀ := actualSingleMarkDivisorSection F 2
private abbrev u₀ := actualSingleMarkDivisorSection (G F) 2
private abbrev e := actualSingleMarkDivisorLine_baseChangeIso F (r (R := R)) 2

set_option maxHeartbeats 1450000 in
-- The affine ground lift, line, and residue marks use the original pullback data.
/-- A normalized generating complementary section on the true closed fibre
and surjectivity of the actual original section map give the relative
projective-line morphism respecting every original mark. -/
theorem exists_actualTrinion_markedRelativeLineMorphism_of_residueSection
    (K : Type) [Field K] (ρ : Polynomial K →+* R) (u : unit (Y F) ⟶ N F)
    [IsIso (pull (τ F 2) u)]
    (h₀ : letI := actualMarkFrame (G F) 0 2 (by decide)
      actualMarkedLineRatio (u₀ F) (τ F 0) u = 0)
    (h₁ : letI := actualMarkFrame (G F) 1 2 (by decide)
      actualMarkedLineRatio (u₀ F) (τ F 1) u = 1)
    (hSurj : Function.Surjective
      (actualGroundPullbackSection (q F) (p F) (f F) (H F).w (M F) (N F) (e F).hom ⊤)) :
    ∃ a : X F ⟶ Line K R ρ, a ≫ toBase K R ρ = q F ∧
      ∀ i, σ F i ≫ a = originalRelativeMark K (basePoint K R ρ) i := by
  obtain ⟨t, ht⟩ := exists_actualGlobalUnitSectionLift (q F) (p F) (f F) (H F).w
    (M F) (N F) (e F).hom hSurj u
  have hw (i : Fin 3) : τ F i ≫ f F = r (R := R) ≫ σ F i :=
    cartesianMarks_fst (q F) (r (R := R)) (σ F) F.prestable.section_eq i
  let : IsIso (pull (σ F 2) t) :=
    actualClosedMarkDivisorSection_isIso_of_residueGenerator F 2 (σ F 2) (τ F 2) (f F) (hw 2)
      (e F) t u ht
  have ht₀ : pull (f F) (t₀ F) ≫ (e F).hom = u₀ F := by
    change (unitPullbackIso (f F)).inv ≫
      (Scheme.Modules.pullback (f F)).map (t₀ F) ≫ (e F).hom = u₀ F
    rw [actualSingleMarkDivisorSection_baseChange]
    exact (unitPullbackIso (f F)).inv_hom_id_assoc _
  let : IsIso (pull (τ F 0) (u₀ F)) := actualMarkFrame (G F) 0 2 (by decide)
  let : IsIso (pull (τ F 1) (u₀ F)) := actualMarkFrame (G F) 1 2 (by decide)
  let : IsIso (pull (σ F 0) (t₀ F)) := actualMarkFrame F 0 2 (by decide)
  let : IsIso (pull (σ F 1) (t₀ F)) := actualMarkFrame F 1 2 (by decide)
  have he₀ := actualClosedMarkSectionRatio_eq_residue (σ F 0) (τ F 0) (f F) (hw 0)
    (e F) (t₀ F) t (u₀ F) u ht₀ ht
  have he₁ := actualClosedMarkSectionRatio_eq_residue (σ F 1) (τ F 1) (f F) (hw 1)
    (e F) (t₀ F) t (u₀ F) u ht₀ ht
  have hd : IsUnit (actualMarkedLineRatio (t₀ F) (σ F 1) t -
      actualMarkedLineRatio (t₀ F) (σ F 0) t) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_sub, ← he₀, ← he₁, h₀, h₁, sub_zero]
    exact one_ne_zero
  exact exists_actualTrinion_markedRelativeLineMorphism_of_complementarySection F K ρ t hd

end WP.AlgebraicGeometry.MarkedCurves
