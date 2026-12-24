import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshOverlapAdapted

/-! Test adapted columns against one target chart. -/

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

variable {d r : ℕ}

abbrev values := Γ(F.prestable.curve,c.U.val)

theorem evaluation_zero :
    letI := c.algebra
    c.evaluation c.t = 0 := by
  let _ := c.algebra
  change c.t ∈ RingHom.ker c.evaluation.toRingHom
  rw [c.kernel]
  exact Ideal.subset_span rfl

def image (u : c.valuesˣ) : Rˣ :=
  letI := c.algebra
  Units.map c.evaluation.toMonoidHom u

theorem adapted_of_values [Nontrivial R] {s : ℕ} (u w : c.valuesˣ)
    (x : SectionBasis G d r) {y : SectionBasis G d s}
    (z : SectionBasis F d (r + d)) (v : c.Extension h y)
    (hz : ∀ j, z.val (Fin.castAdd d j) = raiseSection F k h (x.val j))
    (hc : letI := c.algebra
          ∀ j : Fin d, c.readJet d (z.val (Fin.natAdd r j)) =
            Jets.mk (R := R) c.t d ((w : c.values) ^ d * (c.t * u) ^ j.val)) :
    Jets.Adapted (Iso.refl G) (Iso.refl F) (c.image u) (c.image w) x y z v.frame :=
  letI := c.algebra
  Jets.of_refl (x := x) (y := y) (z := z) (v := v.frame)
    c.t c.evaluation c.regular c.evaluation_zero u w (raiseSection F k h) (c.readJet d)
    v.old_val hz (fun j => (raise_exact F k h c d _
      (raiseSection_grade F k h d _ (y.mem j))).mpr ⟨_,y.mem j,rfl⟩)
    v.jet_val hc

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
