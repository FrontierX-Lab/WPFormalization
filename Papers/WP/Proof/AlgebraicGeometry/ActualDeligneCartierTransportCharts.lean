import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCartierOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetTransport

/-! A common chart for an arbitrary affine comparison of actual marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open ArbitraryLogarithmic Coefficients TopologicalSpace

namespace Fresh

variable {R D : Type} [CommRing R] [CommRing D] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

structure Transport where
  f : G.prestable.curve ⟶ F.prestable.curve
  affine : IsAffineHom f
  mark : ∃ t, last G ≫ f = t ≫ last F
  prior : (Scheme.Modules.pullback f).obj (L (old F h)) ≅ L (old G k)
  now : (Scheme.Modules.pullback f).obj (L F) ≅ L G
  natural : (Scheme.Modules.pullback f).map (inclusionLine F h) ≫ now.hom =
    prior.hom ≫ inclusionLine G k

namespace Transport

variable {F h G k} (a : Transport F h G k) (x : Chart F h) (y : Chart G k)

def overlap : G.prestable.curve.affineOpens := by
  let q := G.prestable.projection
  let : IsProper q := G.prestable.proper
  let : G.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let _ := a.affine
  exact ⟨(a.f ⁻¹ᵁ x.U.val) ⊓ y.U.val,
    (x.U.property.preimage a.f).inf y.U.property⟩

theorem contains : last G ⁻¹ᵁ (a.overlap x y).val = ⊤ := by
  apply top_unique
  intro p _
  obtain ⟨t,ht⟩ := a.mark
  constructor
  · change (last G ≫ a.f) p ∈ x.U.val
    rw [ht]
    exact show t p ∈ last F ⁻¹ᵁ x.U.val by rw [x.contains]; trivial
  · exact show p ∈ last G ⁻¹ᵁ y.U.val by rw [y.contains]; trivial

theorem right : a.overlap x y ≤ y.U :=
  inf_le_right (a := a.f ⁻¹ᵁ x.U.val) (b := y.U.val)
def target : Chart G k := y.shrink (a.right x y) (a.contains x y)

theorem left : (a.target x y).U.val ≤ a.f ⁻¹ᵁ x.U.val := inf_le_left

end Transport

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
