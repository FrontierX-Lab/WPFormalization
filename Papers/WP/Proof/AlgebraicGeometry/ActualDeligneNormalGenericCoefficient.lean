import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalCalibrated
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalLocalFactor

/-! A unit on each patch of the landing chart calibrated at its generic point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable Retained.Valuation SepTree.Cutting Clutch.Contract
open ArbitraryLogarithmic
local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Normal
variable {S T W : Scheme.{0}} {g n : ℕ} {R : Type} [CommRing R]
    {A : StableMarkedCurveFamily S g (n + 1)} {B : StableMarkedCurveFamily T g n}
    {p : S ⟶ pt ℂ} {q : T ⟶ pt ℂ} (D : Drop A)
    (C : MarkedChartSpan p q D.old B W)
    (w : pt R ⟶ W) (u : pt R ⟶ S) (v : pt R ⟶ T)
    (x : TripleFrame B) (y : TripleFrame A)
    (a : WP.Geometry.SectionConormal.unit S ≅ markedCotangent A 0)

local notation "G" => cartesianStableFamily A u
local notation "F" => cartesianStableFamily B v

variable (hr : 2 < 2 * g + n) [IsDomain R] [Algebra ℂ R]
local notation "η" => Spec.algebraMap R (FractionRing R)

def Generic (b : Rˣ) : Prop :=
  Calibrated D C (η ≫ w) (η ≫ u) (η ≫ v) x y a
    (Units.map (Spec.preimage η).hom.toMonoidHom b)

include hr in
theorem generic_coefficient [IsIntegrallyClosed R]
    (hl : w ≫ C.left = u) (hv : w ≫ C.right = v) (hu : Safe (B := A) (η ≫ u)) :
    ∃ b : Rˣ, Generic D C w u v x y a b := by
  let L := FractionRing R
  let _ : Algebra ℂ L := ((algebraMap R L).comp (algebraMap ℂ R)).toAlgebra
  obtain ⟨e,he⟩ := through_exists D C (η ≫ w) (η ≫ u) (η ≫ v)
    (by rw [Category.assoc,hl]) (by rw [Category.assoc,hv]) hu
  obtain ⟨c⟩ := chart_exists (cartesianStableFamily A (η ≫ u)) 0
  obtain ⟨z⟩ := c.upgrade_exists (retained_stable (η ≫ u) hu)
    (across (x.read (η ≫ v)) e) hr
  obtain ⟨b,hb⟩ := Retained.Valuation.value_regular B A v u 0 hr x y a
    (retained_stable (η ≫ u) hu) e z
  refine ⟨b,_,e,c,z,he,?_⟩
  unfold Spec.algebraMap
  rw [Spec.preimage_map]
  exact hb

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
