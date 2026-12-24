import Papers.WP.Proof.AlgebraicGeometry.ActualValuedOriginalMarkedModel

/-! Track the two distinct points introduced on each new tail. -/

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

variable [Algebra ℂ R]

/-- Two marks lift to the affine tail with coordinates zero and one. -/
structure TailPair {p : S ⟶ B} [IsSeparated p] {s : B ⟶ S}
    (F : AxisChart p s) (d : R) (D : Patch F.inc F.away.ι (F.projection d))
    (u v : B ⟶ D.src) : Prop where
  zero : ∃ y, y ≫ F.tail d D = u ∧ y ≫ F.tailCoord d = value (0 : R)
  one : ∃ y, y ≫ F.tail d D = v ∧ y ≫ F.tailCoord d = value (1 : R)

/-- Every modification comes with its pair of marked tail sections. -/
inductive MarkedChain {I : Type} :
    {S Y : Scheme.{0}} → (S ⟶ B) → (Y ⟶ S) → (I → (B ⟶ S)) → (I → (B ⟶ Y)) → Prop
  | refl {S : Scheme.{0}} (p : S ⟶ B) (t : I → (B ⟶ S)) : MarkedChain p (𝟙 S) t t
  | step {S T : Scheme.{0}} {p : S ⟶ B} [IsSeparated p] {s : B ⟶ S}
      (F : AxisChart p s) {d : R} (hd : d ≠ 0) (hm : ¬IsUnit d)
      (D : Patch F.inc F.away.ι (F.projection d)) (f : T ⟶ D.src)
      {t : I → (B ⟶ S)} {w : I → (B ⟶ D.src)} {v : I → (B ⟶ T)}
      (hw : ∀ i, w i ≫ D.down = t i)
      (pair : ∃ i j, TailPair F d D (w i) (w j))
      (h : MarkedChain (D.down ≫ p) f w v) : MarkedChain p (f ≫ D.down) t v

theorem MarkedChain.forget {I : Type} {p : S ⟶ B} {f : Y ⟶ S}
    {t : I → (B ⟶ S)} {v : I → (B ⟶ Y)} (h : MarkedChain p f t v) : Chain p f := by
  induction h with
  | refl => exact Chain.refl _
  | step F hd hm D g _ _ _ ih => exact Chain.step F hd hm D g ih

variable [IsDomain R] [ValuationRing R] {I : Type} [Finite I]
    {p : S ⟶ Spec (CommRingCat.of R)} [IsSeparated p]
local notation "o" => IsLocalRing.closedPoint R

/-- Simultaneously move all colliding sections to the new affine tail,
leaving every other section on the unchanged open. -/
theorem split_witness (t : I → (B ⟶ S)) (h : ∀ k, Nonempty (AxisChart p (t k)))
    (ht : Function.Injective t) (i j : I) (hij : i ≠ j) (he : t j o = t i o)
    (F : AxisChart p (t i)) :
    ∃ (d : R) (D : Patch F.inc F.away.ι (F.projection d)) (w : I → (B ⟶ D.src)),
      d ≠ 0 ∧ ¬IsUnit d ∧ (∀ l, w l ≫ D.down = t l) ∧
      (∀ l, Nonempty (AxisChart (D.down ≫ p) (w l))) ∧
      ∃ k, t k o = t i o ∧ w k o ≠ w i o ∧ TailPair F d D (w i) (w k) := by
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
  obtain ⟨y, hy, hy'⟩ := htail k hk
  obtain ⟨z, hz, hz'⟩ := htail i rfl
  refine ⟨d, D, w, hd, hm, hw, hw', k, hk, ?_, ⟨⟨z, hz, by rw [hz', hi]⟩,
    ⟨y, hy, by rw [hy', hk']⟩⟩⟩
  intro h₀
  rw [← hy, ← hz, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₀
  have h₁ := congrArg (F.tailCoord d) ((F.tail d D).isOpenEmbedding.injective h₀)
  change (y ≫ F.tailCoord d) o = (z ≫ F.tailCoord d) o at h₁
  rw [hy', hz', hk', hi] at h₁
  exact value_apart _ _ (by simp) _ _ h₁

end WP.AlgebraicGeometry.MarkedCurves.SepTree
