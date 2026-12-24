import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonFaithful

/-! The frame read from a comparison point determines that point. -/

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

variable {A : Type} [CommRing A] [Algebra ℂ A] {q : Y ⟶ Spec (CommRingCat.of A)}
    (J : IsPullback j q F.prestable.projection (Spec.algebraMap ℂ A))
    (x : Points C (Spec.algebraMap ℂ A))

omit [Algebra ℂ A] in
theorem pull_unique {X : Scheme.{0}} {B : Type} [CommRing B]
    {t : X ⟶ Spec (CommRingCat.of B)} {v : Y ⟶ X} {Q : Coordinates X}
    {L : AffineFrame t Q (weight m g) none} {a b : Frames q m g}
    (ha : Reduces v a.2 L) (hb : Reduces v b.2 L) : a = b := by
  obtain ⟨⟨O, P, x, y, _, _, _, _, _, _⟩, s, u, _, _, _, _, _⟩ := a
  obtain ⟨⟨R, T, z, w, _, _, _, _, _, _⟩, f, k, _, _, _, _, _⟩ := b
  obtain ⟨ea, ax, ay⟩ := ha
  obtain ⟨eb, bx, by'⟩ := hb
  have h₁ : O = R := ea.opensU.symm.trans eb.opensU
  have h₂ : P = T := ea.opensV.symm.trans eb.opensV
  subst R T
  have h₃ : x = z := ea.coordU.symm.trans eb.coordU
  have h₄ : y = w := ea.coordV.symm.trans eb.coordV
  have h₅ : s = f := funext fun i => (ax i).symm.trans (bx i)
  have h₆ : u = k := funext fun i => (ay i).symm.trans (by' i)
  subst z w f k
  rfl

def read : Frames q m g :=
  ⟨_, (standardAffineFrame (E)).baseChange (table_pull C J x)⟩

theorem read_reduces : Reduces (total C J x) (read C J x).2 (standardAffineFrame (E)) :=
  (standardAffineFrame (E)).reduces_baseChange (table_pull C J x)

theorem read_base : specArrow ((read C J x).2.point rfl) = base C x :=
  parameter_readout (base_ground C x) (table_pull C J x) (read_reduces C J x)

theorem read_injective (hc : C.Universal) : Function.Injective (read C J) := by
  intro a b h
  have hb : base C a = base C b := by rw [← read_base C J a, ← read_base C J b, h]
  apply faithful C J a b hc hb
  have ha := read_reduces C J a
  rw [h] at ha
  apply ha.hom_ext (read_reduces C J b)
  change total C J a ≫ PencilGrad.family m g = total C J b ≫ PencilGrad.family m g
  rw [(table_pull C J a).w, (table_pull C J b).w, hb]

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
