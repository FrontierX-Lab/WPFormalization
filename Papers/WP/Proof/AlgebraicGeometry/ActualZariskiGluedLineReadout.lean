import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameCoefficients
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineUnitGluing

/-! The glued line recovers its chosen original overlap coefficients by
comparing its genuine local frames as isomorphisms of sheaves of modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X, U) ⟶ Γ(X, V) :=
  X.presheaf.map (homOfLE h).op

variable
  (diag : ∀ i, res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i) = 1)
  (cocycle : ∀ i j k, let T := O i ⊓ (O j ⊓ O k)
    res (show T ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left)) (u i j) *
      res (show T ≤ O j ⊓ O k from inf_le_right) (u j k) =
      res (show T ≤ O i ⊓ O k from le_inf inf_le_left (inf_le_right.trans inf_le_right)) (u i k))

/-- The comparison of the restricted actual frames has the prescribed
coefficient, including on any smaller open of the original overlap. -/
theorem actualZariskiGluedLine_frameComparisonCoefficient {V : X.Opens} {i j : ι}
    (hi : V ≤ O i) (hj : V ≤ O j) :
    (actualOpenUnitIsoCoefficient
      ((actualOpenFrame_restrict hj (actualZariskiGluedLine_overFrame O u diag cocycle j)).symm ≪≫
        actualOpenFrame_restrict hi (actualZariskiGluedLine_overFrame O u diag cocycle i)) :
      Γ(X, V)) = res (le_inf hi hj) (u i j) := by
  let e := actualZariskiGluedLine_overFrame O u diag cocycle j
  let v : Γ(actualZariskiGluedLine O u, V) := e.inv.val.app (op (Over.mk (homOfLE hj)))
    (1 : Γ(X, V))
  have hv := congrArg (fun f => (show Γ(X, V) from
    f.val.app (op (Over.mk (homOfLE hj))) (1 : Γ(X, V)))) e.inv_hom_id
  change (show Γ(X, V) from e.hom.val.app (op (Over.mk (homOfLE hj))) v) =
    (1 : Γ(X, V)) at hv
  change (show Γ(X, V) from
      (actualZariskiGluedLine_overFrame O u diag cocycle i).hom.val.app
        (op (Over.mk (homOfLE hi))) v) = _
  refine (actualZariskiGluedLine_overFrame_transition O u diag cocycle hi hj v).trans ?_
  calc
    _ = res (le_inf hi hj) (u i j) * 1 :=
      congrArg (fun r : Γ(X, V) => res (le_inf hi hj) (u i j) * r) hv
    _ = _ := mul_one _

end WP.AlgebraicGeometry
