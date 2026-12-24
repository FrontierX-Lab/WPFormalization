import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalThroughBaseChange

/-! The value of the gauge on an arbitrary stable local test. -/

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

def Calibrated (s : Rˣ) : Prop :=
  ∃ (h : HasFiniteGeometricAutomorphisms (Relative.retained G 0)) (e : F ≅ kept G 0 h)
      (c : Chart G 0) (z : c.Upgrade h (across (x.read v) e)),
    Through D C w u v e ∧ s = value B A v u 0 h e x y a z

variable (hr : 2 < 2 * g + n) [IsLocalRing R] [Algebra ℂ R]

include hr in
theorem calibration (hl : w ≫ C.left = u) (hv : w ≫ C.right = v)
    (hu : Safe (B := A) u) :
    ∃ s : Rˣ, Calibrated D C w u v x y a s := by
  obtain ⟨e,he⟩ := through_exists D C w u v hl hv hu
  obtain ⟨c⟩ := chart_exists G 0
  obtain ⟨z⟩ := c.upgrade_exists (retained_stable u hu) (across (x.read v) e) hr
  exact ⟨_,_,e,c,z,he,rfl⟩

include hr in
theorem calibrations_agree {K : Type} [CommRing K] [IsLocalRing K] [Algebra ℂ K]
    (t : pt K ⟶ pt R)
    {w' : pt K ⟶ W} {u' : pt K ⟶ S} {v' : pt K ⟶ T}
    {s : Rˣ} {s' : Kˣ} (hs : Calibrated D C w u v x y a s)
    (hs' : Calibrated D C w' u' v' x y a s')
    (hw : t ≫ w = w') (hu : t ≫ u = u') (hv : t ≫ v = v') :
    Units.map (Spec.preimage t).hom.toMonoidHom s = s' := by
  subst w' u' v'
  obtain ⟨h,e,c,z,he,rfl⟩ := hs
  obtain ⟨h',d,b,Z,hd,rfl⟩ := hs'
  exact value_pull B A v u t 0 h e hr x y a z h' d
    (through_square D C w u v e t d he hd) Z

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
