import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonFrame

/-! The comparison frame and both table arrows commute with change of base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison

open PencilGrad Variation

local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n m : ℕ} {hr : 2 < 2 * g + n}
    {P Y S : Scheme.{0}} {F : StableMarkedCurveFamily K g n}
    (C : MarkedChartSpan (𝟙 K) (models hr m).ground F (models hr m).family P)
    {j : Y ⟶ F.prestable.curve} {p : Y ⟶ S} {r : S ⟶ K}
    (H : IsPullback j p F.prestable.projection r)

local notation "M" => models hr m
local notation "D" => ordered m g n
local notation "E" => universalParameter m g

variable {Z T : Scheme.{0}} {k : Z ⟶ F.prestable.curve} {t : Z ⟶ T} {s : T ⟶ K}
    (G : IsPullback k t F.prestable.projection s) {f : Z ⟶ Y} {b : T ⟶ S}
    (hf : f ≫ j = k) (hb : f ≫ p = t ≫ b)
    {x : Points C r} {y : Points C s} (hy : b ≫ x.val = y.val)

include hf hb hy in
theorem total_comp : f ≫ total C H x = total C G y := by
  have he : f ≫ lift C H x = lift C G y := by
    apply C.leftCart.hom_ext
    · rw [Category.assoc, lift_left, lift_left, hf]
    · rw [Category.assoc, lift_down, lift_down, ← Category.assoc, hb, Category.assoc, hy]
  rw [total, ← Category.assoc, he]

include hy in
theorem base_comp : b ≫ base C x = base C y := by rw [base, ← Category.assoc, hy]

variable {A : Type} [CommRing A] [Algebra ℂ A] {q : Y ⟶ Spec (CommRingCat.of A)}
    (J : IsPullback j q F.prestable.projection (Spec.algebraMap ℂ A))
    (x : Points C (Spec.algebraMap ℂ A))

variable {B : Type} [CommRing B] [Algebra ℂ B] {q' : Z ⟶ Spec (CommRingCat.of B)}
    (J' : IsPullback k q' F.prestable.projection (Spec.algebraMap ℂ B))
    {u : Z ⟶ Y} {a : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A)}
    (hu : u ≫ j = k) (ha : u ≫ q = q' ≫ a) (y : Points C (Spec.algebraMap ℂ B))
    (he : a ≫ x.val = y.val)

include hu ha he in
theorem read_comp : Reduces u (read C J' y).2 (read C J x).2 := by
  have ho : a ≫ Spec.algebraMap ℂ A = Spec.algebraMap ℂ B := by
    rw [← x.property, ← Category.assoc, he, y.property]
  have H' : IsPullback u q' q a := by
    apply IsPullback.of_right _ ha J
    rw [hu, ho]
    exact J'
  let L : Frames q' m g := ⟨_, (read C J x).2.baseChange H'⟩
  have hL : Reduces u L.2 (read C J x).2 := (read C J x).2.reduces_baseChange H'
  have h' := hL.comp (read_reduces C J x)
  rw [total_comp C J J' hu ha he] at h'
  rw [← pull_unique (a := L) (b := read C J' y) h' (read_reduces C J' y)]
  exact hL

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
