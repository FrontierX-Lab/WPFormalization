import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedParameterRigidity

/-! An affine family with a unique parameter and joint surjectivity on geometric points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis

variable {K : Type} [Field K]

/-- Restrict the actual marked conic to the open affine patch. -/
abbrev affineChart (π : Equiv.Perm (Fin 4)) := cartesianStableFamily (chart π) inclusion

private def forget_label {T X Y : Scheme.{0}} {f : X ⟶ T} {g : Y ⟶ T}
    (s : Fin 4 → (T ⟶ X)) (t : Fin 4 → (T ⟶ Y)) (π : Equiv.Perm (Fin 4))
    (d : MarkedFamilyIso f g (fun i => s (π i)) (fun i => t (π i))) :
    MarkedFamilyIso f g s t :=
  ⟨d.iso, d.hom_over, fun i => by
    obtain ⟨j, rfl⟩ := π.surjective i
    exact d.marks j⟩

private def underlying {T V W : Scheme.{0}} (G : StableMarkedCurveFamily T 0 4)
    (π : Equiv.Perm (Fin 4))
    (hs : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks π.toEmbedding G))
    (l : V ⟶ T) (a b : W ⟶ V)
    (f : cartesianStableFamily (cartesianStableFamily
      (actualStableSelectedMarks π.toEmbedding G hs) l) a ⟶
      cartesianStableFamily (cartesianStableFamily
        (actualStableSelectedMarks π.toEmbedding G hs) l) b) :
    cartesianStableFamily G (a ≫ l) ⟶ cartesianStableFamily G (b ≫ l) := by
  let H := actualStableSelectedMarks π.toEmbedding G hs
  let d := (cartesianStableFamilyComposition l a).app H
  let e := (cartesianStableFamilyComposition l b).app H
  let k : cartesianStableFamily H (a ≫ l) ⟶ cartesianStableFamily H (b ≫ l) :=
    d.inv ≫ f ≫ e.hom
  exact forget_label (f := pullback.snd G.prestable.projection (a ≫ l))
    (g := pullback.snd G.prestable.projection (b ≫ l))
    (cartesianStableFamily G (a ≫ l)).prestable.marks
    (cartesianStableFamily G (b ≫ l)).prestable.marks π k

theorem parameter_unique (π : Equiv.Perm (Fin 4)) (a b : Spec (CommRingCat.of K) ⟶ Patch ℂ)
    (h : a ≫ base = b ≫ base)
    (f : cartesianStableFamily (affineChart π) a ⟶ cartesianStableFamily (affineChart π) b) :
    a = b :=
  point_injective a b h (underlying model π (chart π).stable inclusion a b f)

private theorem patch_ground (i : Fin 3) : openPatch ℂ i ≫ axis = base := by
  have hg (b : Bool) : (ProjectiveMarkedSmoothing.baseEmbedding ℂ ≫
      linePolynomialChart ℂ b) ≫ axis =
      ProjectiveMarkedSmoothing.baseEmbedding ℂ ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))) := by
    rw [Category.assoc, linePolynomialChart_ground]
  fin_cases i
  · rfl
  · exact (hg true).trans (hg false).symm
  change (ProjectiveMarkedSmoothing.baseEmbedding ℂ ≫ linePolynomialChart ℂ false ≫
    P1AffineSymmetries.reflection ℂ) ≫ axis = _
  rw [Category.assoc, Category.assoc, P1AffineSymmetries.reflection_ground]
  exact (Category.assoc _ _ _).symm

open GlobalStability

private theorem patch_lift (π : Equiv.Perm (Fin 4))
    (a : Spec (CommRingCat.of K) ⟶ projectiveLine ℂ) :
    ∃ (σ : Equiv.Perm (Fin 4)) (z : Spec (CommRingCat.of K) ⟶ Patch ℂ),
      a ≫ axis = z ≫ base ∧
      Nonempty (cartesianStableFamily (chart π) a ⟶ cartesianStableFamily (affineChart σ) z) := by
  let ρ := GlobalStability.inducedFieldMap ℂ K a
  let h := GlobalStability.inducedFieldMap_ne_one ℂ K a
  let z := GeneralMarkedFibre.openPoint ℂ K ρ h
  let i := fieldPatch ℂ K a
  let σ := π.trans (SmoothParameterChanges.labelPermutation i)
  have hz : z = fieldLocalMap ℂ K a := by
    apply (cancel_mono (ProjectiveMarkedSmoothing.baseEmbedding ℂ)).mp
    exact (GeneralMarkedFibre.openPoint_embedding ℂ K ρ h).trans (inducedFieldPoint ℂ K a)
  refine ⟨σ, z, ?_, ?_⟩
  · rw [hz, ← patch_ground i, ← Category.assoc, fieldLocalMap_triangle]
  let e := affineComparison ρ h
  let k := geometricFibreIso ℂ K a
  have hg : k.hom ≫ GeneralFieldFibre.structureMorphism ℂ K ρ =
      pullback.snd (model).prestable.projection a := geometricFibreIso_ground ℂ K a
  let f : cartesianStableFamily (chart π) a ⟶ cartesianStableFamily (chart σ) (z ≫ inclusion) := by
    refine ⟨k ≪≫ e.iso.symm, ?_, ?_⟩
    · change (k.hom ≫ e.iso.inv) ≫ pullback.snd (model).prestable.projection (point ρ h) = _
      exact (Category.assoc _ _ _).trans ((congrArg (fun m => k.hom ≫ m)
        e.symm.hom_over).trans hg)
    intro j
    have hm : fibreMarks (model).prestable a (π j) ≫ k.hom =
        GeneralMarkedFibre.fieldMark ℂ K ρ (σ j) := geometricFibreIso_mark ℂ K a (π j)
    change fibreMarks (model).prestable a (π j) ≫ k.hom ≫ e.iso.inv =
      fibreMarks (model).prestable (point ρ h) (σ j)
    rw [← Category.assoc, hm, ← e.marks, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨f ≫ ((cartesianStableFamilyComposition inclusion z).app (chart σ)).inv⟩

/-- The affine chart and the finitely many re-orderings suffice over the original field. -/
theorem geometric_patch_lift {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S 0 4) [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S) :
    ∃ (π : Equiv.Perm (Fin 4)) (z : Spec (CommRingCat.of K) ⟶ Patch ℂ),
      y ≫ p = z ≫ base ∧ Nonempty (cartesianStableFamily F y ⟶
        cartesianStableFamily (affineChart π) z) := by
  obtain ⟨π, a, ha, ⟨b⟩⟩ := geometric_lift p F y
  obtain ⟨σ, z, hz, ⟨c⟩⟩ := patch_lift π a
  exact ⟨σ, z, ha.trans hz, ⟨b ≫ c⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart
