import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalGenericCoefficient

/-! At every stable point the regular unit agrees with the original determinant formula. -/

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

open IsLocalRing

include hr in
theorem specialize_unit (hl : w ≫ C.left = u) (hv : w ≫ C.right = v)
    {b : Rˣ} (hb : Generic D C w u v x y a b)
    (l : pt ℂ ⟶ pt R) (U : S.Opens) (hU : ∀ z ∈ U, Keeps A.prestable z)
    (hlU : (l ≫ u) (closedPoint ℂ) ∈ U) :
    Calibrated D C (l ≫ w) (l ≫ u) (l ≫ v) x y a
      (Units.map (Spec.preimage l).hom.toMonoidHom b) := by
  obtain ⟨M⟩ := local_test l
  have hj : Safe (B := A) (M.j ≫ u) := by
    intro z
    apply hU
    apply ((specializes_closedPoint z).map (M.j ≫ u).continuous).mem_open U.isOpen
    rw [Scheme.Hom.comp_apply,M.centre]
    exact hlU
  obtain ⟨s,hs⟩ := calibration D C (M.j ≫ w) (M.j ≫ u) (M.j ≫ v) x y a hr
    (by rw [Category.assoc,hl]) (by rw [Category.assoc,hv]) hj
  let _ : Algebra ℂ (FractionRing R) :=
    ((algebraMap R (FractionRing R)).comp (algebraMap ℂ R)).toAlgebra
  have h₁ := calibrations_agree D C (M.j ≫ w) (M.j ≫ u) (M.j ≫ v) x y a hr M.t hs hb
    (by rw [← Category.assoc,M.generic]) (by rw [← Category.assoc,M.generic])
    (by rw [← Category.assoc,M.generic])
  have hjb : s = Units.map (Spec.preimage M.j).hom.toMonoidHom b := by
    apply Units.ext
    apply M.inj
    rw [← M.generic,Spec.preimage_comp] at h₁
    exact congrArg Units.val h₁
  have h₂ : Safe (B := A) (l ≫ u) := by
    intro z
    rw [Subsingleton.elim z (closedPoint ℂ)]
    exact hU _ hlU
  obtain ⟨s',hs'⟩ := calibration D C (l ≫ w) (l ≫ u) (l ≫ v) x y a hr
    (by rw [Category.assoc,hl]) (by rw [Category.assoc,hv]) h₂
  have hc := calibrations_agree D C (M.j ≫ w) (M.j ≫ u) (M.j ≫ v) x y a hr M.c hs hs'
    (by rw [← Category.assoc,M.special]) (by rw [← Category.assoc,M.special])
    (by rw [← Category.assoc,M.special])
  have h₃ : Units.map (Spec.preimage l).hom.toMonoidHom b = s' := by
    rw [← M.special,Spec.preimage_comp]
    rw [hjb] at hc
    exact hc
  exact h₃.symm ▸ hs'

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
