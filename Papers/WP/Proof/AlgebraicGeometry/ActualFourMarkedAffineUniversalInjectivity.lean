import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedUniqueAffineLift

/-! Universal injectivity of the represented affine comparisons. -/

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

variable {S T : Scheme.{0}} {g n : ℕ}
    (p : S ⟶ Spec (CommRingCat.of ℂ)) (q : T ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S g n) (G : StableMarkedCurveFamily T g n)
    {Y : Over (pullback p q)}
    (e : (actualStableChartComparison p q F G).obj.RepresentableBy Y)

private def readout {Z : Scheme.{0}} (u : Z ⟶ Y.left) (y : Z ⟶ S) (z : Z ⟶ T)
    (hy : u ≫ Y.hom ≫ pullback.fst p q = y) (hz : u ≫ Y.hom ≫ pullback.snd p q = z)
    (h : y ≫ p = z ≫ q) :
    cartesianStableFamily F y ⟶ cartesianStableFamily G z := by
  have ht : u ≫ Y.hom = pullback.lift y z h := by
    apply pullback.hom_ext
    · rw [Category.assoc, hy, pullback.lift_fst]
    rw [Category.assoc, hz, pullback.lift_snd]
  let d : Over.mk (pullback.lift y z h) ⟶ Y := Over.homMk u ht
  exact actualStableChartPointEquiv p q F G y z h (e.homEquiv d)

include e in
/-- A represented comparison with monomorphic map to the product inherits
field-valued uniqueness from the original family on the chart. -/
theorem comparison_point_injective [Mono Y.hom]
    (hu : ∀ (L : Type) [Field L] (a b : Spec (CommRingCat.of L) ⟶ T),
      a ≫ q = b ≫ q → (cartesianStableFamily G a ⟶ cartesianStableFamily G b) → a = b) :
    UniversallyInjective (Y.hom ≫ pullback.fst p q) := by
  apply ((tfae_universallyInjective _).out 1 2).mpr
  intro L _ u v h
  let y := u ≫ Y.hom ≫ pullback.fst p q
  let a := u ≫ Y.hom ≫ pullback.snd p q
  let b := v ≫ Y.hom ≫ pullback.snd p q
  have hc (w : Spec (CommRingCat.of L) ⟶ Y.left) :
      (w ≫ Y.hom ≫ pullback.fst p q) ≫ p = (w ≫ Y.hom ≫ pullback.snd p q) ≫ q := by
    simp only [Category.assoc, pullback.condition]
  have ha : y ≫ p = a ≫ q := hc u
  have hb : y ≫ p = b ≫ q := (congrArg (fun t => t ≫ p) h).trans (hc v)
  let m := readout p q F G e u y a rfl rfl ha
  let k := readout p q F G e v y b h.symm rfl hb
  have hab := hu L a b (ha.symm.trans hb) (inv m ≫ k)
  apply (cancel_mono Y.hom).mp
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]
    exact h
  rw [Category.assoc, Category.assoc]
  exact hab

/-- The original affine chart has affine, universally injective, locally quasi-finite
representatives over arbitrary stable four-pointed test families. -/
theorem affine_representative (D : StableMarkedCurveFamily S 0 4) (π : Equiv.Perm (Fin 4)) :
    ∃ Z : Over (pullback p base),
      Nonempty ((actualStableChartComparison p base D (affineChart π)).obj.RepresentableBy Z) ∧
      IsAffineHom (Z.hom ≫ pullback.fst p base) ∧
      LocallyOfFinitePresentation (Z.hom ≫ pullback.fst p base) ∧
      UniversallyInjective (Z.hom ≫ pullback.fst p base) ∧
      LocallyQuasiFinite (Z.hom ≫ pullback.fst p base) := by
  let : IsAffine (Patch ℂ) := isAffine_of_isAffineHom (OriginalMarkedCartier.markedBaseIso ℂ).hom
  have haf : IsAffineHom base := isAffineHom_of_isAffine _
  have hfa : IsAffineHom (pullback.fst p base) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p base).flip haf
  have : Smooth axis := originalProjectiveLine_smooth ℂ
  have : IsOpenImmersion inclusion := inferInstance
  have : LocallyOfFinitePresentation base := inferInstance
  obtain ⟨Z, ⟨E⟩, hm, ha, hp, _, _⟩ := exists_actualStableGenusZeroMonomorphicDiagonal
    (cartesianStableFamily D (pullback.fst p base))
    (cartesianStableFamily (affineChart π) (pullback.snd p base))
    (pullback.fst p base ≫ p) (by decide)
  have hu := comparison_point_injective p base D (affineChart π) E
    (fun _ _ a b => parameter_unique π a b)
  exact ⟨Z, ⟨E⟩, by infer_instance, by infer_instance, hu, by infer_instance⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart
