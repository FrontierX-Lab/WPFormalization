import Papers.WP.Proof.Local.CutTree.TreePathHolonomy

/-! Tree transport restricts to a coarser cut when each removed wall
contracts to a vertex and contributes weight one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.CutTree

open SimpleGraph

universe u v w
variable {V : Type u} {W : Type v} {K : Type w} [Group K]
  {T : SimpleGraph V} {U : SimpleGraph W}

/-- Weights pulled back through a native tree collapse carry exactly the
coarse path product, even along a walk which traverses removed walls. -/
theorem treePathProduct_of_contracted_edges (hT : T.IsTree) (hU : U.IsTree)
    (F : V → W) (hF : ∀ a b, T.Adj a b → F a = F b ∨ U.Adj (F a) (F b))
    (w : W → W → K) (hDiag : ∀ a, w a a = 1)
    (hInv : ∀ a b, U.Adj a b → w b a = (w a b)⁻¹) (a b : V) :
    treePathProduct hT (fun x y => w (F x) (F y)) a b = treePathProduct hU w (F a) (F b) := by
  have hPullInv (x y : V) (hxy : T.Adj x y) : w (F y) (F x) = (w (F x) (F y))⁻¹ := by
    rcases hF x y hxy with h | h
    · rw [h,hDiag,inv_one]
    · exact hInv _ _ h
  let p := (hT.existsUnique_path a b).exists.choose
  have hWalk {x y : V} (q : T.Walk x y) :
      treeWalkProduct (fun x y => w (F x) (F y)) q = treePathProduct hU w (F x) (F y) := by
    induction q with
    | nil => exact (treePathProduct_self hU w hInv _).symm
    | @cons x y z e q ih =>
      rw [treeWalkProduct_cons,ih,treePathProduct_trans hU w hInv (F x) (F y) (F z)]
      congr 1
      rcases hF x y e with he | he
      · rw [he,hDiag,treePathProduct_self hU w hInv]
      · exact (treePathProduct_adj hU w hInv he).symm
  rw [treePathProduct_eq_walk hT _ hPullInv p,hWalk p]

#print axioms treePathProduct_of_contracted_edges

end WP.V5.Local.CutTree
