import Papers.WP.Proof.AlgebraicGeometry.ActualValuedCollisionScale

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

variable [Algebra ℂ R] [IsDomain R] [ValuationRing R] {I : Type} [Finite I]
    {p : S ⟶ Spec (CommRingCat.of R)} [IsSeparated p]
local notation "o" => IsLocalRing.closedPoint R

/-- Simultaneously move all colliding sections to the new affine tail,
leaving every other section on the unchanged open. -/
theorem split_pair (t : I → (B ⟶ S)) (h : ∀ k, Nonempty (AxisChart p (t k)))
    (ht : Function.Injective t) (i j : I) (hij : i ≠ j) (he : t j o = t i o)
    (F : AxisChart p (t i)) :
    ∃ (d : R) (D : Patch F.inc F.away.ι (F.projection d)) (w : I → (B ⟶ D.src)),
      d ≠ 0 ∧ ¬IsUnit d ∧ (∀ l, w l ≫ D.down = t l) ∧
      (∀ l, Nonempty (AxisChart (D.down ≫ p) (w l))) ∧
      ∃ k, t k o = t i o ∧ w k o ≠ w i o := by
  obtain ⟨d, k, r, hd, hm, hk, hi, hk', hr⟩ := collision_scale t
    (fun l => (h l).some.section_eq) ht i j hij he F
  obtain ⟨D⟩ := F.make_patch d
  have lifts (l : I) :
      ∃ v : B ⟶ D.src, v ≫ D.down = t l ∧ Nonempty (AxisChart (D.down ≫ p) v) ∧
        (t l o = t i o → ∃ y, y ≫ F.tail d D = v ∧ y ≫ F.tailCoord d = value (r l)) := by
    by_cases hh : t l o = t i o
    · obtain ⟨a, ha, ha'⟩ := hr l hh
      obtain ⟨y, hy, hy'⟩ := F.divisible_lift d D a (r l) ha'
      exact ⟨y ≫ F.tail d D, hy.trans ha,
        AxisChart.recenter _ _ (F.tail_base d D) rfl hy', fun _ => ⟨y, rfl, hy'⟩⟩
    obtain ⟨w, hw, hw'⟩ := F.apart_lift d D (t l) (h l).some hh
    exact ⟨w, hw, hw', fun h' => (hh h').elim⟩
  choose w hw hw' htail using lifts
  refine ⟨d, D, w, hd, hm, hw, hw', k, hk, ?_⟩
  obtain ⟨y, hy, hy'⟩ := htail k hk
  obtain ⟨z, hz, hz'⟩ := htail i rfl
  intro h₀
  rw [← hy, ← hz, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₀
  have h₁ := congrArg (F.tailCoord d) ((F.tail d D).isOpenEmbedding.injective h₀)
  change (y ≫ F.tailCoord d) o = (z ≫ F.tailCoord d) o at h₁
  rw [hy', hz', hk', hi] at h₁
  exact value_apart _ _ (by simp) _ _ h₁

end WP.AlgebraicGeometry.MarkedCurves.SepTree
