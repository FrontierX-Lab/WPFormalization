import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalOverlapIso

/-! Exact determinant and cotangent factors at a marked comparison point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable Retained.Valuation
open ComplexEtale ComplexEtale.Forget Pieces Clutch.Contract
open Filter
open scoped _root_.Topology
local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Normal
variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
variable {i j : Index Z} {S : Q.Pairs} {x y : Model e}
    (hx : x ∈ (Q i).coordinates.domain) (hy : y ∈ (Q j).coordinates.domain)
    (α : Q.curve i x ⟶ Q.curve j y) {w : Point (S i j).W}
    (hα : (Q.comparisonOfIso hx hy α).Factors (S i j).span w)
include hx hy hα in
theorem mark_factor (k : Fin (n + 1)) :
    factor S i j k w = (markValue k (asFamilyIso α)
      (pulledFrame (Q.family i).family ((Q i).coordinates.point x) k ((Q i).frames k))
      (pulledFrame (Q.family j).family ((Q j).coordinates.point y) k ((Q j).frames k))).val := by
  rw [factor_point hx hy α hα,markValue,pulledFrame_span]
  unfold scalarOf complexPointEval
  rw [Scheme.Hom.id_appTop, Category.id_comp]
  rfl

theorem det_factor {i j : Index Y} {R : P.Pairs} {x y : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (a : P.curve i x ⟶ P.curve j y) {w : Point (R i j).W}
    (ha : (P.comparisonOfIso hx hy a).Factors (R i j).span w)
    (X : DetFrames P) :
    detFactor R X i j w =
      (((X i).read ((P i).coordinates.point x)).transition
        ((X j).read ((P j).coordinates.point y)) (asFamilyIso a)).val := by
  let _ := (R i j).affine
  obtain ⟨hl,hr,z,hz,h₁,h₂⟩ := ha
  exact chart_eval (R i j).span w (X i) (X j) hl hr a z hz h₁ h₂

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
