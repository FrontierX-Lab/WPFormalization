import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCommonFrameMap

/-! Regular local coefficients induce an injection of the full graded section ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite
open scoped DirectSum

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι : Type} (O : ι → X.Opens)

variable (F : Frames M O) (G : Frames N O) (a : M ⟶ N)

variable (u v : ∀ i j, Γ(X, O i ⊓ O j)) (c : ∀ i, Γ(X, O i))
    (h : ∀ i j, openCoefficientRestriction (inf_le_left : O i ⊓ O j ≤ O i) (c i) * u i j =
      v i j * openCoefficientRestriction (inf_le_right : O i ⊓ O j ≤ O j) (c j))

def Regular (c : ∀ i, Γ(X, O i)) :=
  ∀ i, IsLeftRegular (openCoefficientRestriction (inf_le_right : ⊤ ⊓ O i ≤ O i) (c i))

theorem ringMap_injective (hc : Regular O c) : Function.Injective (ringMap O u v c h) := by
  let q := powerMap O u v c h
  have eq : (ringMap O u v c h).toAddMonoidHom = DirectSum.map q := by
    apply DirectSum.addHom_ext
    intro d x
    exact (ringMap_of O u v c h d x).trans (DirectSum.map_of q d x).symm
  change Function.Injective (ringMap O u v c h).toAddMonoidHom
  rw [eq]
  refine (DirectSum.map_injective q).mpr ?_
  intro d x y he
  apply Subtype.ext
  funext i
  exact ((hc i).pow d) (congrArg (fun z => z.val i) he)

theorem mapInFrames_injective (hr : Regular O (value O F G a)) :
    Function.Injective (mapInFrames O F G a) := by
  unfold mapInFrames algebraMapOf
  exact ringMap_injective O _ _ _ _ hr

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
