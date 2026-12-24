import Papers.WP.Proof.External.Classical.ActualLineTwistCancellation

/-! Interchange of two internal Hom variables on the actual Zariski site. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

variable {X : Scheme.{0}} (A B N : X.Modules)

private abbrev evalPair (U : X.Opens) :
    Γ(B, U) →ₗ[Γ(X, U)] Γ(homSheaf X B N, U) →ₗ[Γ(X, U)] Γ(N, U) :=
  (evaluation X B N U).flip

private theorem evalPair_res {U V : X.Opens} (h : V ≤ U) (b : Γ(B, U))
    (t : Γ(homSheaf X B N, U)) :
    N.presheaf.map (homOfLE h).op (evalPair B N U b t) =
      evalPair B N V (B.presheaf.map (homOfLE h).op b)
        ((homSheaf X B N).presheaf.map (homOfLE h).op t) :=
  (overMapValue_naturality X B N U t le_rfl h b).symm

private abbrev applyAt (U : X.Opens) (b : Γ(B, U)) :=
  actualBilinearSectionLeft X B (homSheaf X B N) N (evalPair B N) (evalPair_res B N) U b

private abbrev value {U V : X.Opens} (h : V ≤ U)
    (s : HomSection X A (homSheaf X B N) U) (b : Γ(B, V)) : HomSection X A N V :=
  restrict X A (homSheaf X B N) h s ≫ applyAt B N V b


private theorem value_apply {U V : X.Opens} (h : V ≤ U)
    (s : HomSection X A (homSheaf X B N) U) (b : Γ(B, V)) (W : (Over V)ᵒᵖ)
    (a : Γ(A, W.unop.left)) :
    (value A B N h s b).val.app W a =
      evalPair B N W.unop.left (B.presheaf.map W.unop.hom.op b)
        ((restrict X A (homSheaf X B N) h s).val.app W a) := rfl

private theorem value_add {U V : X.Opens} (h : V ≤ U)
    (s : HomSection X A (homSheaf X B N) U) (b c : Γ(B, V)) :
    value A B N h s (b + c) = value A B N h s b + value A B N h s c := by
  ext W a
  change (value A B N h s (b + c)).val.app W a =
    (value A B N h s b).val.app W a + (value A B N h s c).val.app W a
  rw [value_apply, value_apply, value_apply, map_add, LinearMap.map_add, LinearMap.add_apply]

private theorem value_smul {U V : X.Opens} (h : V ≤ U)
    (s : HomSection X A (homSheaf X B N) U) (r : Γ(X, V)) (b : Γ(B, V)) :
    value A B N h s (r • b) = r • value A B N h s b := by
  ext W a
  rw [smul_app, value_apply, value_apply, B.map_smul W.unop.hom r b,
    (evalPair B N W.unop.left).map_smul, LinearMap.smul_apply]

private theorem value_restrict {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V)
    (s : HomSection X A (homSheaf X B N) U) (b : Γ(B, V)) :
    value A B N (k.trans h) s (B.presheaf.map (homOfLE k).op b) =
      restrict X A N k (value A B N h s b) := by
  ext Z a
  let T : (Over V)ᵒᵖ := op (Over.mk (Z.unop.hom ≫ homOfLE k))
  change (value A B N (k.trans h) s (B.presheaf.map (homOfLE k).op b)).val.app Z a =
    (value A B N h s b).val.app T a
  rw [value_apply, value_apply, ← B.presheaf.map_comp_apply]
  rfl


private def valueLinear {U V : X.Opens} (h : V ≤ U)
    (s : HomSection X A (homSheaf X B N) U) :
    Γ(B, V) →ₗ[Γ(X, V)] HomSection X A N V where
  toFun := value A B N h s
  map_add' b c := value_add A B N h s b c
  map_smul' r b := value_smul A B N h s r b

private def swapSection {U : X.Opens} (s : HomSection X A (homSheaf X B N) U) :
    HomSection X B (homSheaf X A N) U where
  val.app V := ModuleCat.ofHom (valueLinear A B N V.unop.hom.le s)
  val.naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    exact value_restrict A B N V.unop.hom.le f.unop.left.le s b

private def swapLinear (U : X.Opens) :
    HomSection X A (homSheaf X B N) U →ₗ[Γ(X, U)] HomSection X B (homSheaf X A N) U where
  toFun := swapSection A B N
  map_add' s t := by
    ext V b
    change value A B N V.unop.hom.le (s + t) b =
      value A B N V.unop.hom.le s b + value A B N V.unop.hom.le t b
    ext W a
    rfl
  map_smul' r s := by
    ext V b
    change value A B N V.unop.hom.le (r • s) b =
      X.presheaf.map V.unop.hom.op r • value A B N V.unop.hom.le s b
    ext W a
    rw [smul_app, value_apply, value_apply]
    let T : (Over U)ᵒᵖ := op (Over.mk (W.unop.hom ≫ V.unop.hom))
    let E := evalPair B N W.unop.left (B.presheaf.map W.unop.hom.op b)
    change E (X.presheaf.map (W.unop.hom ≫ V.unop.hom).op r • s.val.app T a) =
      X.presheaf.map W.unop.hom.op (X.presheaf.map V.unop.hom.op r) • E (s.val.app T a)
    rw [op_comp, X.presheaf.map_comp_apply, E.map_smul]

/-- Evaluate the second variable first on every subopen. -/
def internalHomSwap : homSheaf X A (homSheaf X B N) ⟶ homSheaf X B (homSheaf X A N) where
  val.app U := ModuleCat.ofHom (swapLinear A B N U.unop)
  val.naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change swapSection A B N (restrict X A (homSheaf X B N) f.unop.le s) =
      restrict X B (homSheaf X A N) f.unop.le (swapSection A B N s)
    ext W b
    change value A B N W.unop.hom.le (restrict X A (homSheaf X B N) f.unop.le s) b =
      value A B N (W.unop.hom ≫ f.unop).le s b
    ext Z a
    rfl

set_option maxHeartbeats 1250000 in
-- Twice swapping acts by ordinary restriction of both inputs to their common open.
theorem internalHomSwap_twice :
    internalHomSwap A B N ≫ internalHomSwap B A N = 𝟙 _ := by
  apply schemeHom_ext_apply
  intro U s
  change swapSection B A N (swapSection A B N s) = s
  ext V a
  change value B A N V.unop.hom.le (swapSection A B N s) a = s.val.app V a
  ext W b
  let T : (Over U)ᵒᵖ := op (Over.mk (W.unop.hom ≫ V.unop.hom))
  let f : T.unop ⟶ V.unop := Over.homMk W.unop.hom
  let R := evaluation X B N W.unop.left
  let r := W.unop.hom.op
  have hh : s.val.app T (A.presheaf.map r a) =
      restrict X B N W.unop.hom.le (s.val.app V a) :=
    PresheafOfModules.naturality_apply s.val f.op a
  change R (s.val.app T (A.presheaf.map r a)) (B.presheaf.map (𝟙 W.unop.left).op b) =
    R (restrict X B N W.unop.hom.le (s.val.app V a)) b
  rw [op_id, B.presheaf.map_id, hh]
  rfl

/-- Interchanging the two contravariant variables is an actual sheaf isomorphism. -/
def internalHomSwapIso : homSheaf X A (homSheaf X B N) ≅ homSheaf X B (homSheaf X A N) where
  hom := internalHomSwap A B N
  inv := internalHomSwap B A N
  hom_inv_id := internalHomSwap_twice A B N
  inv_hom_id := internalHomSwap_twice B A N

end WP.NefFoundations.NativeCuts
