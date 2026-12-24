import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLine

/-! The coefficient at any sheet is the determinant ratio of its own marked isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

open WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R : P.Pairs} {i j : Index Y} {x y : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (a : P.curve i x ⟶ P.curve j y) (k : DetFrames P)

def detScalar : ℂ :=
  (((k i).read ((P i).coordinates.point x)).transition
    ((k j).read ((P j).coordinates.point y)) (asFamilyIso a)).val

theorem detFactor_point {w : Point (R i j).W}
    (ha : (P.comparisonOfIso hx hy a).Factors (R i j).span w) :
    detFactor R k i j w = detScalar a k := by
  let _ := (R i j).affine
  obtain ⟨h₁,h₂,z,hz,hl,hr⟩ := ha
  exact chart_eval (R i j).span w (k i) (k j) h₁ h₂ a z hz hl hr

theorem detScalar_comp {l : Index Y} {z : Model d}
    (b : P.curve j y ⟶ P.curve l z) :
    detScalar (P := P) (i := i) (j := l) (x := x) (y := z) (a ≫ b) k =
      detScalar a k * detScalar b k := by
  have he : asFamilyIso (a ≫ b) = asFamilyIso a ≪≫ asFamilyIso b := Iso.ext rfl
  unfold detScalar
  rw [he, Triple.transition_comp _ ((k j).read ((P j).coordinates.point y)),
    Units.val_mul, mul_comm]

theorem detSheet (R : P.Pairs) {K : Set (Model d)} (hK : K ⊆ (P j).coordinates.domain)
    (v : P.Sheets i j x K) :
    detFactor R k i j (sheetEquiv R hx hK v).val.2 = detScalar (P := P) v.2 k :=
  detFactor_point hx (hK v.1.property) v.2 k (valueOf_spec R hx hK v)

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
