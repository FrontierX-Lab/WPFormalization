import Papers.WP.Proof.AlgebraicGeometry.ActualValuedUnchangedPatch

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

open Generic
variable [Algebra ℂ R] {p : S ⟶ Spec (CommRingCat.of R)} {f : Y ⟶ S}
    {L : Type} [Field L] (φ : R →+* L) (hφ : Function.Injective φ)

include hφ in
theorem Chain.unchanged (h : Chain p f) : Unchanged p f (Spec.map (CommRingCat.ofHom φ)) := by
  induction h with
  | refl => intro; intros; infer_instance
  | @step S T q _ s F d hd _ D g _ ih =>
    have hu : IsUnit (BaseChange.scalarValue ℂ L (φ.comp (AxisChart.parameter d))) := by
      change IsUnit (φ (AxisChart.parameter d X))
      rw [show AxisChart.parameter d X = d from Polynomial.eval₂_X _ _]
      exact isUnit_iff_ne_zero.mpr (fun e => hd (hφ (e.trans (map_zero φ).symm)))
    obtain ⟨a, ha⟩ := hu
    have h₁ : Unchanged (RelativeP1.toBase ℂ R (AxisChart.parameter d))
        (AxisChart.contract d) (Spec.map (CommRingCat.ofHom φ)) :=
      original (conic_square (AxisChart.parameter d) φ a ha)
      (line_square (AxisChart.parameter d) φ)
    have h₂ : Unchanged (F.mapped d ≫ RelativeP1.toBase ℂ R (AxisChart.parameter d))
        (F.projection d) (Spec.map (CommRingCat.ofHom φ)) := Unchanged.restrict h₁
      (IsPullback.of_hasPullback (F.mapped d) (AxisChart.contract d)).flip
    have e : F.mapped d ≫ RelativeP1.toBase ℂ R (AxisChart.parameter d) = F.inc ≫ q := by
      rw [AxisChart.mapped, Category.assoc, RelativeP1.polynomialChart_ground]
      exact F.base
    rw [e] at h₂
    intro Z t m he
    exact Unchanged.comp (patch D F.cover h₂) ih t m he

include hφ in
theorem Chain.generic (h : Chain p f) {u : U ⟶ S} {v : U ⟶ Spec (CommRingCat.of L)}
    (sq : IsPullback u v p (Spec.map (CommRingCat.ofHom φ))) :
    ∃ w : U ⟶ Y, w ≫ f = u ∧ IsPullback w v (f ≫ p) (Spec.map (CommRingCat.ofHom φ)) := by
  have := h.unchanged φ hφ u v sq.w
  let e := asIso (pullback.snd f u)
  let w := e.inv ≫ pullback.fst f u
  have hw : w ≫ f = u := by
    rw [show w = _ from rfl, Category.assoc, pullback.condition]
    exact e.inv_hom_id_assoc _
  have hw' : IsPullback w (𝟙 U) f u := by
    exact (IsPullback.of_hasPullback f u).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [w]) (by simp [e]) (by simp) (by simp)
  exact ⟨w, hw, by simpa only [Category.id_comp] using hw'.paste_vert sq⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree
