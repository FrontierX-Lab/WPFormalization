import Papers.WP.Proof.AlgebraicGeometry.ActualAffineMonoEtaleSingleTestIff

/-! A necessary and sufficient condition for the explicit conic atlas. -/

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

local notation "one" => (1 : Equiv.Perm (Fin 4))

/-- The full chart statement, for the actual stable marked moduli problem. -/
def ConicAtlas : Prop :=
  ∀ {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 0 4),
    ∃ Y : Equiv.Perm (Fin 4) → Over (pullback p base),
      (∀ π, Nonempty ((actualStableChartComparison p base F (affineChart π)).obj.RepresentableBy
        (Y π))) ∧
      (∀ π, IsAffineHom ((Y π).hom ≫ pullback.fst p base) ∧
        LocallyOfFinitePresentation ((Y π).hom ≫ pullback.fst p base) ∧
        Etale ((Y π).hom ≫ pullback.fst p base) ∧ Mono ((Y π).hom ≫ pullback.fst p base) ∧
        FormallyUnramified ((Y π).hom ≫ pullback.fst p base) ∧
        UniversallyInjective ((Y π).hom ≫ pullback.fst p base) ∧
        LocallyQuasiFinite ((Y π).hom ≫ pullback.fst p base)) ∧
      (∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
        ∃ (π : Equiv.Perm (Fin 4)) (z : Spec (CommRingCat.of K) ⟶ (Y π).left),
          z ≫ (Y π).hom ≫ pullback.fst p base = y) ∧
      ∀ x : S, ∃ (π : Equiv.Perm (Fin 4)) (z : (Y π).left), ((Y π).hom ≫ pullback.fst p base) z = x

private def same_labels {T : Scheme.{0}} (F : StableMarkedCurveFamily T 0 4) :
    F ⟶ permute F (one).symm :=
  ⟨Iso.refl _, Category.id_comp _, fun _ => Category.comp_id _⟩

private theorem recover_local {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S 0 4) {Y : Over (pullback p base)}
    (e : (actualStableChartComparison p base F (affineChart one)).obj.RepresentableBy Y)
    (u : S ⟶ Y.left) (hu : u ≫ Y.hom ≫ pullback.fst p base = 𝟙 S) :
    ∃ w : S ⟶ Patch ℂ, p = w ≫ base ∧
      Nonempty (MarkedFamilyIso F.prestable.projection (familyProjection ℂ w)
        F.prestable.marks (familyMark ℂ w)) := by
  let w := u ≫ Y.hom ≫ pullback.snd p base
  have hw : 𝟙 S ≫ p = w ≫ base := by
    rw [← hu]
    simp only [w, Category.assoc, pullback.condition]
  have he : u ≫ Y.hom = pullback.lift (𝟙 S) w hw := by
    apply pullback.hom_ext
    · rw [Category.assoc, hu, pullback.lift_fst]
    rw [Category.assoc, pullback.lift_snd]
  let v : Over.mk (pullback.lift (𝟙 S) w hw) ⟶ Y := Over.homMk u he
  let f := actualStableChartPointEquiv p base F (affineChart one) _ _ hw (e.homEquiv v)
  let g := same_labels F ≫ (cartesianStableFamilyIdentity.app (permute F (one).symm)).inv
  exact ⟨w, (Category.id_comp _).symm.trans hw, ⟨g.trans (to_conic F one _ _ f)⟩⟩

/-- Necessity of the single lifting test uses only the identity labeling. -/
theorem boundary_of_etale_atlas (h : ConicAtlas) : BoundaryTest := by
  intro R _ _ a _ ha _ p F z i F₀ hg _ k
  obtain ⟨Y, E, H, _⟩ := h p F
  let e := (E one).some
  let m : F₀ ⟶ cartesianStableFamily (affineChart one) z :=
    from_conic F₀ one z ((inv (same_labels F₀)).trans k)
  let v : Over.mk (pullback.lift i z hg) ⟶ Y one :=
    (e.homEquiv (X := Over.mk (pullback.lift i z hg))).symm
      ((actualStableChartPointEquiv p base F (affineChart one) i z hg).symm m)
  let d := (Y one).hom ≫ pullback.fst p base
  have hv : v.left ≫ d = i := by
    unfold d
    rw [← Category.assoc, Over.w]
    exact pullback.lift_fst _ _ _
  have hI : Ideal.span {a} ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, pow_two, ha]
  have hd : IsAffineHom d := (H one).1
  have he : Etale d := (H one).2.2.1
  obtain ⟨u, hu⟩ := SmallExtension.affine_lift d _ hI v.left hv
  exact recover_local p F e u hu

/-- The smooth case and every other infinitesimal test are accounted for in this
equivalence, including over non-Noetherian and nonreduced complex schemes. -/
theorem conicAtlas_iff_boundary : ConicAtlas ↔ BoundaryTest :=
  ⟨boundary_of_etale_atlas, fun h _ p F => etale_atlas_of_boundary p F h⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart
