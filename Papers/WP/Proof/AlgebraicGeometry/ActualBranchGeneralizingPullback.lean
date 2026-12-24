import Papers.WP.Proof.AlgebraicGeometry.ActualBranchFiniteCriterion

/-! Generizations over a residue field and lifts after arbitrary base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {N D S X Y : Scheme.{0}} {j : N ⟶ D}
    {u : X ⟶ N} {v : Y ⟶ D} {r : X ⟶ Y}

theorem FiniteGeometricLifts.pull (h : FiniteGeometricLifts j)
    (e : IsPullback u r j v) : FiniteGeometricLifts r := by
  intro L _ _ y
  apply (h L (y ≫ v)).of_injOn (f := fun s => s ≫ u)
  · intro s hs
    change s ≫ r = y at hs
    change (s ≫ u) ≫ j = y ≫ v
    rw [Category.assoc, e.w, ← Category.assoc, hs]
  intro s hs t ht he
  exact e.hom_ext he ((show s ≫ r = y from hs).trans (show t ≫ r = y from ht).symm)

theorem pull_generalizing [IsPreimmersion v] (e : IsPullback u r j v)
    (h : GeneralizingMap j) : GeneralizingMap r := by
  have : IsPreimmersion u := MorphismProperty.of_isPullback e.flip inferInstance
  intro x y hy
  have h₀ : v y ⤳ j (u x) := by
    rw [← Scheme.Hom.comp_apply, e.w]
    exact hy.map v.continuous
  obtain ⟨a, ha, he⟩ := h h₀
  obtain ⟨b, hb, hb'⟩ := Scheme.exists_preimage_of_isPullback e a y he
  exact ⟨b, u.isEmbedding.isInducing.specializes_iff.mp (hb.symm ▸ ha), hb'⟩

def induced (j : N ⟶ D) (p : D ⟶ S) (y : Y ⟶ S) :
    pullback (j ≫ p) y ⟶ pullback p y :=
  pullback.lift (pullback.fst _ _ ≫ j) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

theorem induced_pullback (j : N ⟶ D) (p : D ⟶ S) (y : Y ⟶ S) :
    IsPullback (pullback.fst (j ≫ p) y) (induced j p y) j (pullback.fst p y) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (.of_hasPullback p y)
  rw [show induced j p y ≫ pullback.snd p y = _ from pullback.lift_snd _ _ _]
  exact .of_hasPullback _ _


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
