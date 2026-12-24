import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonNaturality

/-! Restore the stable parameter map using a surjective test for the open locus. -/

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

variable {a : S ⟶ Spec (CommRingCat.of (param m g))} {v : Y ⟶ curve (universalParameter m g)}
    (hv : IsPullback v p (PencilGrad.family m g) a)

include H hv in
theorem ordered_map {Z : Scheme.{0}} {b : Z ⟶ S} (hb : Surjective b)
    (c : Z ⟶ (M).base) (hd : b ≫ a = c ≫ baseTable hr m)
    (hm : ∀ i, b ≫ mark H i ≫ v = c ≫ inclusion hr m ≫ (D).point i) :
    ∃ u : S ⟶ (M).base, u ≫ baseTable hr m = a ∧
      ∀ i, u ≫ inclusion hr m ≫ (D).point i = mark H i ≫ v := by
  have hs (i) : (mark H i ≫ v) ≫ PencilGrad.family m g = a := by
    rw [Category.assoc, hv.w, mark_down_assoc]
  obtain ⟨d, ⟨ht, he⟩, _⟩ := (D).factors a (fun i => mark H i ≫ v) hs
  have hr' : b ≫ d = c ≫ inclusion hr m := by
    apply ((D).factors (b ≫ a) (fun i => b ≫ mark H i ≫ v)
      (fun i => by rw [Category.assoc b, hs])).unique
    · exact ⟨by rw [Category.assoc, ht], fun i => by rw [Category.assoc, he]⟩
    · exact ⟨by rw [Category.assoc, hd], fun i => by rw [Category.assoc, hm]⟩
  have hrange : Set.range d ⊆ Set.range (inclusion hr m) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := b.surjective x
    exact ⟨c y, congrArg (fun w => w y) hr'.symm⟩
  let u := IsOpenImmersion.lift (inclusion hr m) d hrange
  have hu : u ≫ inclusion hr m = d := IsOpenImmersion.lift_fac _ _ _
  refine ⟨u, ?_, fun i => ?_⟩
  · rw [baseTable, ← Category.assoc, hu, ht]
  · rw [← Category.assoc, hu, he]

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
