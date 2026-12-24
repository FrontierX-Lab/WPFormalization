import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneDeterminantSquare

/-! The three powers on the fibre after retaining any subset missing one mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open ArbitraryLogarithmic WP.Geometry.Prestable

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Chart

variable {R : Type} [CommRing R] {g n : ℕ}
    {F : StableMarkedCurveFamily (pt R) g (n + 1)}
    {k : Fin (n + 1)} (c : Chart F k)
    (h : HasFiniteGeometricAutomorphisms (Relative.retained F k))

open Retained.Valuation
local notation "G" => kept F k h



variable (x : Triple (kept F k h))

structure Upgrade where
  two : c.Extension h x.two
  three : c.Extension h x.three
  four : c.Extension h x.four

theorem upgrade_exists [IsLocalRing R] [Algebra ℂ R] (hr : 2 < 2 * g + n) :
    Nonempty (c.Upgrade h x) := by
  obtain ⟨a⟩ := c.extension_exists h hr le_rfl x.two
  obtain ⟨b⟩ := c.extension_exists h hr (by decide) x.three
  obtain ⟨w⟩ := c.extension_exists h hr (by decide) x.four
  exact ⟨⟨a,b,w⟩⟩

variable {c h x}

def Upgrade.triple (z : c.Upgrade h x) : Triple F where
  dim₂ := x.dim₂ + 2
  dim₃ := x.dim₃ + 3
  dim₄ := x.dim₄ + 4
  two := z.two.frame
  three := z.three.frame
  four := z.four.frame

end Chart

variable {R : Type} [CommRing R] {g n : ℕ}
    {A B : StableMarkedCurveFamily (pt R) g n}

def across (x : Triple A) (e : A ≅ B) : Triple B :=
  ⟨x.dim₂,x.dim₃,x.dim₄,x.two.move e,x.three.move e,x.four.move e⟩

theorem across_transition (x : Triple A) (e : A ≅ B) (y : Triple B) :
    (across x e).transition y (Iso.refl B) = x.transition y e := by
  have h : x.transition (across x e) e = 1 := by
    simp [Triple.transition,across,SectionBasis.unit_move]
  have hs := x.transition_comp (across x e) y e (Iso.refl B)
  rw [h,mul_one,Iso.trans_refl] at hs
  exact hs.symm

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
