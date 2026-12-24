import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionFibreComplementarySection
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeLineFieldCoordinateIso

/-! The actual rational trinion fibre and its normalized relative line
are compared as literal marked schemes over the same field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.RelativeP1 WP.Geometry.ComponentStability
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1500000 in
-- The actual fibre marking and both field-line projections are retained.
/-- The original three-marked field trinion has a marked isomorphism to
its own-field model with the original finite coordinates 0 and 1. -/
theorem exists_actualTrinionFibre_markedSelfFieldIso
    {S : Scheme.{0}} (F : PointedRationalStableFamily S 3)
    (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    let B := cartesianStableFamily (actualGenusZeroTrinionStableMarkedFamily F) y
    let ρ := Polynomial.evalRingHom (0 : K)
    let s : Fin 3 → (Spec (CommRingCat.of K) ⟶ Line K K ρ) :=
      ![chartMark K K ρ false 0, chartMark K K ρ false 1, chartMark K K ρ true 0]
    ∃ (e : B.prestable.curve ≅ Line K K ρ),
      e.hom ≫ toBase K K ρ = B.prestable.projection ∧
        ∀ i, B.prestable.marks i ≫ e.hom = s i := by
  let B := cartesianStableFamily (actualGenusZeroTrinionStableMarkedFamily F) y
  let ρ := Polynomial.evalRingHom (0 : K)
  let L := Line K K ρ
  let s : Fin 3 → (Spec (CommRingCat.of K) ⟶ L) :=
    ![chartMark K K ρ false 0, chartMark K K ρ false 1, chartMark K K ρ true 0]
  let a := (actualGenusZeroTrinionFibre_markedIso_unique F K y).default
  let n := actualRelativeLine_selfFieldIso K
  have hb : basePoint K K ρ = 𝟙 _ := by
    rw [basePoint, ← Spec.map_id]
    congr 1
    ext r
    exact Polynomial.eval_C
  have hp : n.hom ≫ lineStructureMorphism K = toBase K K ρ := by
    change pullback.fst _ _ ≫ _ = pullback.snd _ _
    rw [pullback.condition]
    exact (congrArg (fun g =>
      pullback.snd (lineStructureMorphism K) (basePoint K K ρ) ≫ g) hb).trans
        (Category.comp_id _)
  refine ⟨a.iso ≪≫ n.symm, ?_, ?_⟩
  · rw [← hp]
    change (a.iso.hom ≫ n.inv) ≫ n.hom ≫ lineStructureMorphism K = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact a.hom_over
  · intro i
    apply (cancel_mono n.hom).mp
    have hs : s i ≫ n.hom = specialPoint K i := by
      change s i ≫ toLine K K ρ = _
      calc
        _ = originalRelativeMark K (basePoint K K ρ) i ≫ toLine K K ρ :=
          congrArg (· ≫ toLine K K ρ) (originalRelativeMark_charts K K ρ i).symm
        _ = basePoint K K ρ ≫ specialPoint K i := originalRelativeMark_fst K _ i
        _ = _ := (congrArg (· ≫ specialPoint K i) hb).trans (Category.id_comp _)
    rw [hs, Category.assoc]
    change B.prestable.marks i ≫ (a.iso.hom ≫ n.inv) ≫ n.hom = _
    rw [Category.assoc a.iso.hom, Iso.inv_hom_id, Category.comp_id]
    exact a.marks i

end WP.AlgebraicGeometry.MarkedCurves
