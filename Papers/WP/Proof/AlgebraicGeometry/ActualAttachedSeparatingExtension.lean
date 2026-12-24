import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedStableFamilies
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedGenericPushout

/-! Stable reduction is preserved by gluing at a separating node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

open WP.Geometry.Prestable

open Cutting

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {g d m l : ℕ}
    {K : Type} [Field K] [Algebra V K]
local notation "S" => Spec (CommRingCat.of V)
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap V K

def ModelExists (V : Type) [CommRing V] {K : Type} [Field K] [Algebra V K]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n) : Prop :=
  ∃ D : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n,
    Nonempty (F ⟶ cartesianStableFamily D (Spec.algebraMap V K))

theorem separating (A : StableMarkedCurveFamily k g (m + 1))
    (B : StableMarkedCurveFamily k d (l + 1)) (F : StableMarkedCurveFamily k (g + d) (m + l))
    (i : A.prestable.curve ⟶ F.prestable.curve) (j : B.prestable.curve ⟶ F.prestable.curve)
    (hi : i ≫ F.prestable.projection = A.prestable.projection)
    (hj : j ≫ F.prestable.projection = B.prestable.projection)
    (hp : IsPushout (A.prestable.marks (Fin.last m)) (B.prestable.marks (Fin.last l)) i j)
    (hm : F.prestable.marks = Fin.addCases (fun t => A.prestable.marks t.castSucc ≫ i)
      (fun t => B.prestable.marks t.castSucc ≫ j))
    (hA : ModelExists V A) (hB : ModelExists V B) : ModelExists V F := by
  obtain ⟨U,⟨u⟩⟩ := hA
  obtain ⟨W,⟨w⟩⟩ := hB
  obtain ⟨D,v,t,hv,ht,hs,_,_,_,_,h⟩ := stable_join U W
  obtain ⟨e,he,he'⟩ := compare_pushouts hp (h K η) u.iso w.iso (u.marks _) (w.marks _)
  refine ⟨D, ⟨⟨e, ?_, ?_⟩⟩⟩
  · change e.hom ≫ pullback.snd D.prestable.projection η = _
    apply hp.hom_ext
    · rw [← Category.assoc, he, Category.assoc, fibreMap_snd, hi]
      exact u.hom_over
    · rw [← Category.assoc, he', Category.assoc, fibreMap_snd, hj]
      exact w.hom_over
  · intro k₀
    change F.prestable.marks k₀ ≫ e.hom = fibreMarks D.prestable η k₀
    rw [hm, fibre_marks_general U.prestable W.prestable D.prestable v t hv ht hs η]
    cases k₀ using Fin.addCases with
    | left x =>
      simp only [Fin.addCases_left]
      rw [Category.assoc, he, ← Category.assoc, u.marks]
      rfl
    | right x =>
      simp only [Fin.addCases_right]
      rw [Category.assoc, he', ← Category.assoc, w.marks]
      rfl

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
