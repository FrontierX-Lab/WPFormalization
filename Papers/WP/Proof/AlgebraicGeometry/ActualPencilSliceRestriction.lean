import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceAdjustmentTest

/-! The action of the universal self-comparison on any marked comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

variable (C : MarkedChartSpan q p G F W) (P : MarkedChartSpan p p F F U)

open MarkedChartSpan
variable {Z : Scheme.{0}} (k : Z ⟶ S) [Mono k]

theorem factors_lift (w : W ⟶ Z) (hw : w ≫ k = C.right)
    (D : MarkedChartSpan q (k ≫ p) G (cartesianStableFamily F k) V) (v : V ⟶ W) :
    D.Factors (C.liftRight k w hw) v ↔ (composeRight k D).Factors C v := by
  constructor
  · rintro ⟨hl, hr, z, hz, hz₁, hz₂⟩
    refine ⟨hl, ?_, z, hz, hz₁, ?_⟩
    · change v ≫ C.right = D.right ≫ k
      rw [← hw, ← Category.assoc, show v ≫ w = D.right from hr]
    change z ≫ C.toRight = D.toRight ≫ pullback.fst F.prestable.projection k
    rw [← C.liftRight_fst k w hw, ← Category.assoc, hz₂]
  rintro ⟨hl, hr, z, hz, hz₁, hz₂⟩
  have h : v ≫ w = D.right := by
    apply (cancel_mono k).mp
    rw [Category.assoc, hw, hr]
    rfl
  refine ⟨hl, h, z, hz, hz₁, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, C.liftRight_fst]
    exact hz₂
  rw [Category.assoc, C.liftRight_snd, ← Category.assoc, hz]
  change (D.projection ≫ v) ≫ w = _
  rw [Category.assoc, h]
  exact D.rightCart.w.symm

def restricted : MarkedChartSpan q (k ≫ p) G (cartesianStableFamily F k)
    (pullback C.right k) :=
  (C.reindex (pullback.fst C.right k)).liftRight k (pullback.snd C.right k)
    pullback.condition.symm

theorem restricted_universal (hc : C.Universal) : (restricted C k).Universal := by
  intro X D
  obtain ⟨v, hv, h⟩ := hc (composeRight k D)
  let w := pullback.lift v D.right hv.2.1
  refine ⟨w, ?_, ?_⟩
  · apply (factors_lift _ k _ _ D w).mpr
    apply C.factors_reindex
    rw [show w ≫ pullback.fst _ _ = v from pullback.lift_fst _ _ _]
    exact hv
  rintro u hu
  have h' := (factors_lift (C.reindex (pullback.fst C.right k)) k _
    pullback.condition.symm D u).mp hu
  apply (cancel_mono (pullback.fst C.right k)).mp
  rw [show w ≫ pullback.fst _ _ = v from pullback.lift_fst _ _ _]
  exact h _ (h'.trans (C.reindex_factors _))

theorem restricted_iso (hc : C.Universal)
    (D : MarkedChartSpan q (k ≫ p) G (cartesianStableFamily F k) V) (hd : D.Universal) :
    ∃ e : V ≅ pullback C.right k,
      e.hom ≫ pullback.fst C.right k ≫ C.left = D.left := by
  obtain ⟨e, h, _⟩ := D.exists_iso (restricted C k) hd (restricted_universal C k hc)
  exact ⟨e, h⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
