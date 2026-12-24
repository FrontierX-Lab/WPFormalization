import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonLift

/-! The scheme of comparisons over a local test reads exactly the frames above the chosen point. -/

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

variable {Z : Scheme.{0}} {k : Z ⟶ F.prestable.curve}
    {B : Type} [CommRing B] [Algebra ℂ B] {q' : Z ⟶ Spec (CommRingCat.of B)}
    (J' : IsPullback k q' F.prestable.projection (Spec.algebraMap ℂ B))
    {u : Z ⟶ Y} (ρ : A →ₐ[ℂ] B) (hu : u ≫ j = k) (ha : u ≫ q = q' ≫ specArrow ρ)
    (y : Points C (Spec.algebraMap ℂ B))

def pointed (y : Points C (Spec.algebraMap ℂ B)) (ρ : A →ₐ[ℂ] B) :=
  {x : Points C (Spec.algebraMap ℂ A) // specArrow ρ ≫ x.val = y.val}

def fibre (hc : C.Universal) (hs : Surjective (specArrow ρ))
    (hu : u ≫ j = k) (ha : u ≫ q = q' ≫ specArrow ρ) :
    pointed C y ρ ≃ {W : Frames q m g // Reduces u (read C J' y).2 W.2} := by
  let f : pointed C y ρ → {W : Frames q m g // Reduces u (read C J' y).2 W.2} :=
    fun z => ⟨read C J z.val, read_comp C J z.val J' hu ha y z.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    exact Subtype.ext (read_injective C J hc (congrArg Subtype.val h))
  · intro W
    obtain ⟨t, ht, he⟩ := lift_frame C J J' ρ hu ha y hc hs W.val W.property
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩

theorem original (F : StableMarkedCurveFamily K g n) :
    IsPullback (𝟙 F.prestable.curve) F.prestable.projection F.prestable.projection
      (Spec.algebraMap ℂ ℂ) := by
  rw [show Spec.algebraMap ℂ ℂ = 𝟙 _ from Spec.map_id _]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

variable (a : A →ₐ[ℂ] ℂ)
def zeroSection : F.prestable.curve ⟶ Y :=
  J.lift (𝟙 _) (F.prestable.projection ≫ specArrow a) (by
    rw [Category.id_comp, Category.assoc, specArrow_over,
      show Spec.algebraMap ℂ ℂ = 𝟙 _ from Spec.map_id _, Category.comp_id])

@[reassoc]
theorem zero_left : zeroSection J a ≫ j = 𝟙 _ := J.lift_fst _ _ _

@[reassoc]
theorem zero_down : zeroSection J a ≫ q = F.prestable.projection ≫ specArrow a :=
  J.lift_snd _ _ _

theorem zero_onto (hs : Surjective (specArrow a)) : Surjective (zeroSection J a) := by
  have he : IsPullback (zeroSection J a) F.prestable.projection q (specArrow a) := by
    apply IsPullback.of_right _ (zero_down J a) J
    rw [zero_left, specArrow_over]
    exact original F
  exact MorphismProperty.of_isPullback he.flip hs

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
