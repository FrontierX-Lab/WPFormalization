import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedInfinityScaling
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedPieces

/-! Scalar extension in the two universal coordinates, retaining both original projections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open ComplexEtale

abbrev eval (x : Model 1) := Polynomial.eval₂RingHom (RingHom.id ℂ) (x 0)
abbrev aValue (b : Bool) (x : Model 1) := eval x (coeffA b)
abbrev bValue (b : Bool) (x : Model 1) := eval x (coeffB b)

theorem a_eq (b : Bool) (x : Model 1) : aValue b x = if b then 1 else x 0 := by
  cases b <;> simp [aValue, eval, coeffA]

theorem b_eq (b : Bool) (x : Model 1) : bValue b x = if b then x 0 else 1 := by
  cases b <;> simp [bValue, eval, coeffB]

variable {g n : ℕ} {U V : Scheme.{0}} (F : StableMarkedCurveFamily U g n) (f : V ⟶ U)

theorem twice :
    ∃ e : cartesianStableFamily (cartesianStableFamily F (𝟙 U)) f ⟶ cartesianStableFamily F f,
      e.iso.hom ≫ pullback.fst _ _ = pullback.fst _ f ≫ pullback.fst F.prestable.projection
        (𝟙 U) := by
  let p := F.prestable.projection
  have h : IsPullback (pullback.fst (pullback.snd p (𝟙 U)) f ≫ pullback.fst p (𝟙 U))
      (pullback.snd _ f) p f := by
    simpa only [Category.comp_id] using
      (IsPullback.of_hasPullback (pullback.snd p (𝟙 U)) f).paste_horiz
        (IsPullback.of_hasPullback p (𝟙 U))
  refine ⟨⟨h.isoPullback, h.isoPullback_hom_snd, ?_⟩, h.isoPullback_hom_fst⟩
  intro k
  change cartesianMarks (pullback.snd p (𝟙 U)) f
    (cartesianMarks p (𝟙 U) F.prestable.marks F.prestable.section_eq)
    (cartesianMarks_snd p (𝟙 U) F.prestable.marks F.prestable.section_eq) k ≫
    h.isoPullback.hom = cartesianMarks p f F.prestable.marks F.prestable.section_eq k
  apply pullback.hom_ext
  · rw [Category.assoc, h.isoPullback_hom_fst, cartesianMarks_fst_assoc,
      cartesianMarks_fst, Category.id_comp, cartesianMarks_fst]
  · rw [Category.assoc, h.isoPullback_hom_snd, cartesianMarks_snd, cartesianMarks_snd]

variable (i : Index normalized) (x : Model 1)

abbrev atCurve := (fullPieces frame).curve i x

abbrev model : Scheme.{0} := projectiveCurve ℂ (aValue i.1 x) (bValue i.1 x)

abbrev toOriginal : (atCurve i x).prestable.curve ⟶ (normalized i.1).family.prestable.curve :=
  pullback.fst _ (atPoint x) ≫ pullback.fst _ (𝟙 X₁)

def coefficientModel : model i x ⟶ (normalized i.1).family.prestable.curve := by
  let _ := (eval x).toAlgebra
  exact projectiveCurveScalarMorphism (Polynomial ℂ) ℂ (coeffA i.1) (coeffB i.1)

abbrev modelMark : aff ℂ ⟶ model i x := mark ℂ (aValue i.1 x) (bValue i.1 x)
abbrev modelBase : model i x ⟶ aff ℂ := toBase ℂ (aValue i.1 x) (bValue i.1 x)

set_option maxHeartbeats 1000000 in
-- The affine chart in the orbit presentation is a twice-pulled family.
theorem fibre_coord :
    ∃ e : model i x ≅ (atCurve i x).prestable.curve,
      e.hom ≫ (atCurve i x).prestable.projection = modelBase i x ∧
      (∀ k, modelMark i x ≫ e.hom = (atCurve i x).prestable.marks k) ∧
      e.hom ≫ toOriginal i x = coefficientModel i x := by
  let _ := (eval x).toAlgebra
  let R := Polynomial ℂ
  let F := (normalized i.1).family
  let A := coeffA i.1
  let B := coeffB i.1
  let U := projectiveCurveBaseChange R ℂ A B
  obtain ⟨m, hm⟩ := twice F (atPoint x)
  have hm' : m.iso.hom ≫ pullback.fst F.prestable.projection (atPoint x) =
      toOriginal i x := hm
  refine ⟨U ≪≫ m.iso.symm, ?_, ?_, ?_⟩
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    have hn : m.iso.inv ≫ (atCurve i x).prestable.projection = pullback.snd _ (atPoint x) :=
      m.symm.hom_over
    rw [hn]
    exact projectiveCurveBaseChange_toBase R ℂ A B
  · intro k
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
    have h : modelMark i x ≫ U.hom = (cartesianStableFamily F (atPoint x)).prestable.marks k :=
      projectiveCurveBaseChange_mark R ℂ A B
    rw [h]
    exact m.symm.marks k
  · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hm', Iso.inv_hom_id_assoc]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
