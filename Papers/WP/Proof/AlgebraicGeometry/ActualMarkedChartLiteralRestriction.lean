import Papers.WP.Proof.AlgebraicGeometry.ActualSimultaneousMarkedFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusOneNodalOpenCharts

/-! Realize restriction of a chart on the literal fibre product, with the
projection to the arbitrary test family explicitly preserved. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g n) (F : StableMarkedCurveFamily S g n)

namespace MarkedChartSpan

variable {q p G F} (C : MarkedChartSpan q p G F W)

variable (t : V ⟶ S)

def restrictRight : MarkedChartSpan q (t ≫ p) G (cartesianStableFamily F t)
    (pullback C.right t) :=
  (C.reindex (pullback.fst C.right t)).liftRight t (pullback.snd C.right t)
    pullback.condition.symm

theorem restrictRight_universal (hc : C.Universal) : (C.restrictRight t).Universal := by
  unfold restrictRight
  intro X B
  let z := pullback.fst C.right t
  let k := pullback.snd C.right t
  obtain ⟨f, ⟨hl, hr, d, hd, hl', hr'⟩, hu⟩ := hc (composeRight t B)
  change f ≫ C.right = B.right ≫ t at hr
  change d ≫ C.projection = B.projection ≫ f at hd
  change d ≫ C.toLeft = B.toLeft at hl'
  change d ≫ C.toRight = B.toRight ≫ pullback.fst F.prestable.projection t at hr'
  let l := pullback.lift f B.right hr
  have h₁ : l ≫ z = f := pullback.lift_fst _ _ _
  have h₂ : l ≫ k = B.right := pullback.lift_snd _ _ _
  let v := pullback.lift d (B.projection ≫ l)
    (show d ≫ C.projection = (B.projection ≫ l) ≫ z by rw [hd, Category.assoc, h₁])
  have hv : v ≫ pullback.fst C.projection z = d := pullback.lift_fst _ _ _
  have hv' : v ≫ pullback.snd C.projection z = B.projection ≫ l := pullback.lift_snd _ _ _
  refine ⟨l, ⟨?_, h₂, v, hv', ?_, ?_⟩, ?_⟩
  · change l ≫ z ≫ C.left = B.left
    rw [← Category.assoc, h₁]
    exact hl
  · change v ≫ pullback.fst C.projection z ≫ C.toLeft = B.toLeft
    rw [← Category.assoc, hv, hl']
  · apply pullback.hom_ext
    · rw [Category.assoc, liftRight_fst]
      change v ≫ pullback.fst C.projection z ≫ C.toRight = _
      rw [← Category.assoc, hv, hr']
    · rw [Category.assoc, liftRight_snd]
      change v ≫ pullback.snd C.projection z ≫ k = _
      rw [← Category.assoc, hv', Category.assoc, h₂]
      exact B.rightCart.w.symm
  rintro m ⟨hm, hm', w, hw, hw₁, hw₂⟩
  apply pullback.hom_ext
  · change m ≫ z = l ≫ z
    rw [h₁]
    apply hu
    refine ⟨?_, ?_, w ≫ pullback.fst C.projection z, ?_, ?_, ?_⟩
    · rw [Category.assoc]; exact hm
    · change (m ≫ z) ≫ C.right = B.right ≫ t
      rw [Category.assoc, show z ≫ C.right = k ≫ t from pullback.condition, ← Category.assoc]
      exact congrArg (fun u => u ≫ t) hm'
    · change (w ≫ pullback.fst C.projection z) ≫ C.projection = B.projection ≫ m ≫ z
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (fun u => u ≫ z) hw
    · rw [Category.assoc]; exact hw₁
    · change (w ≫ pullback.fst C.projection z) ≫ C.toRight =
        B.toRight ≫ pullback.fst F.prestable.projection t
      rw [Category.assoc, ← hw₂, Category.assoc, liftRight_fst]
      rfl
  · exact hm'.trans h₂.symm

end MarkedChartSpan

end WP.AlgebraicGeometry.MarkedCurves
