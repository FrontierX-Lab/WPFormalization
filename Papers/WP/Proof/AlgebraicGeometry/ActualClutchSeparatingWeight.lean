import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingRestrict

/-! The stabilizer weight on the ordered separating boundary factors exactly. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open Contract
variable {S T U : Scheme.{0}} {g h m n : ℕ}
    {A : StableMarkedCurveFamily S g (m + 1)} {B : StableMarkedCurveFamily S h (n + 1)}
    {C : StableMarkedCurveFamily T g (m + 1)} {D : StableMarkedCurveFamily T h (n + 1)}

open SepTree.Cutting

variable (K : Join C D) (f : S ⟶ T)

variable {E : StableMarkedCurveFamily U g (m + 1)} {F : StableMarkedCurveFamily U h (n + 1)}
    (L : Join E F) (q : S ⟶ U)
    [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]

set_option maxHeartbeats 1100000 in
-- Identify both restricted isomorphisms with those of the corresponding base changes.
def comparisonEquiv :
    ((cartesianStableFamily C f ⟶ cartesianStableFamily E q) ×
      (cartesianStableFamily D f ⟶ cartesianStableFamily F q)) ≃
      {w : cartesianStableFamily K.family f ⟶ cartesianStableFamily L.family q //
        Preserves (K.pull f) (L.pull q) w} := by
  let a := fun z : (cartesianStableFamily C f ⟶ cartesianStableFamily E q) ×
      (cartesianStableFamily D f ⟶ cartesianStableFamily F q) =>
    (⟨arrow K L z.1 z.2, preserves_of_sides (K.pull f) (L.pull q) z.1 z.2
      (arrow_i K L z.1 z.2) (arrow_j K L z.1 z.2)⟩ :
      {w : cartesianStableFamily K.family f ⟶ cartesianStableFamily L.family q //
        Preserves (K.pull f) (L.pull q) w})
  apply Equiv.ofBijective a
  constructor
  · intro x y h
    obtain ⟨h₁,h₂⟩ := arrow_injective K L (e := x.1) (a := x.2)
      (e' := y.1) (a' := y.2) (congrArg Subtype.val h)
    exact Prod.ext h₁ h₂
  intro w
  obtain ⟨e,b,he,hb⟩ := restrict (K.pull f) (L.pull q) w.val w.property
  refine ⟨(e,b),Subtype.ext ?_⟩
  change arrow K L e b = w.val
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply (K.pulled_pushout f).hom_ext
  · exact (arrow_i K L e b).trans he.symm
  exact (arrow_j K L e b).trans hb.symm

theorem comparisonEquiv_arrow
    (e : cartesianStableFamily C f ⟶ cartesianStableFamily E q)
    (b : cartesianStableFamily D f ⟶ cartesianStableFamily F q) :
    (comparisonEquiv K f L q (e,b)).val = arrow K L e b := rfl

theorem ordered_stabilizer :
    Nat.card {w : cartesianStableFamily K.family f ⟶ cartesianStableFamily K.family f //
        Preserves (K.pull f) (K.pull f) w} =
      Nat.card (cartesianStableFamily C f ⟶ cartesianStableFamily C f) *
        Nat.card (cartesianStableFamily D f ⟶ cartesianStableFamily D f) := by
  rw [← Nat.card_congr (comparisonEquiv K f K f),Nat.card_prod]

theorem ordered_weight :
    (Nat.card {w : cartesianStableFamily K.family f ⟶ cartesianStableFamily K.family f //
      Preserves (K.pull f) (K.pull f) w} : ℝ)⁻¹ =
    (Nat.card (cartesianStableFamily C f ⟶ cartesianStableFamily C f) : ℝ)⁻¹ *
    (Nat.card (cartesianStableFamily D f ⟶ cartesianStableFamily D f) : ℝ)⁻¹ := by
  rw [ordered_stabilizer,Nat.cast_mul,mul_inv]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
