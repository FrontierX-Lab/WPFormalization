import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOpenModuleLocalization
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Actual compatible module section comparisons on a genuine cover
glue to the original global section module comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)

private abbrev A := Γ(X, ⊤)
private abbrev ringRes {U V : X.Opens} (h : V ≤ U) := X.presheaf.map (homOfLE h).op
private abbrev modRes (M : X.Modules) {U V : X.Opens} (h : V ≤ U) :=
  openModuleRestriction M h

local instance actualZariskiModuleSectionCoverAction (M : X.Modules) (V : X.Opens) :
    Module (A (X := X)) Γ(M, V) :=
  Module.compHom _ (ringRes (le_top : V ≤ ⊤)).hom

private theorem ringRes_comp {U V W : X.Opens} (h : V ≤ U) (g : W ≤ V) (a : Γ(X, U)) :
    ringRes g (ringRes h a) = ringRes (g.trans h) a := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem modRes_comp (M : X.Modules) {U V W : X.Opens} (h : V ≤ U) (g : W ≤ V)
    (a : Γ(M, U)) : modRes M g (modRes M h a) = modRes M (g.trans h) a := by
  change M.val.presheaf.map (homOfLE g).op (M.val.presheaf.map (homOfLE h).op a) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem modRes_ground_smul (M : X.Modules) {U V : X.Opens} (h : V ≤ U)
    (a : A (X := X)) (x : Γ(M, U)) : modRes M h (a • x) = a • modRes M h x := by
  change modRes M h (ringRes (le_top : U ≤ ⊤) a • x) =
    ringRes (le_top : V ≤ ⊤) a • modRes M h x
  rw [map_smulₛₗ]
  exact congrArg (· • modRes M h x) (ringRes_comp le_top h a)

private def compatibleSections (M : X.Modules) : Submodule (A (X := X)) (∀ i, Γ(M, O i)) where
  carrier := {x | ∀ i j,
    modRes M (inf_le_left : O i ⊓ O j ≤ O i) (x i) =
      modRes M (inf_le_right : O i ⊓ O j ≤ O j) (x j)}
  zero_mem' := by intro i j; simp only [Pi.zero_apply, map_zero]
  add_mem' {x y} hx hy := by
    intro i j
    simp only [Pi.add_apply, map_add, hx i j, hy i j]
  smul_mem' a x hx := by
    intro i j
    simp only [Pi.smul_apply, modRes_ground_smul, hx i j]

set_option maxHeartbeats 1000000 in
-- Apply unique gluing in the actual underlying additive sheaf of the module.
private def globalSectionsEquivCompatible (M : X.Modules) (hO : iSup O = ⊤) :
    Γ(M, ⊤) ≃ₗ[A (X := X)] compatibleSections O M := by
  let F : TopCat.Sheaf AddCommGrpCat X.carrier := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let s : Γ(M, ⊤) →ₗ[A (X := X)] compatibleSections O M :=
    { toFun := fun x => ⟨fun i => modRes M le_top x, fun i j => by
        rw [modRes_comp, modRes_comp]⟩
      map_add' x y := by
        apply Subtype.ext
        funext i
        exact map_add (modRes M (le_top : O i ≤ ⊤)) x y
      map_smul' a x := by
        apply Subtype.ext
        funext i
        exact modRes_ground_smul M (le_top : O i ≤ ⊤) a x }
  refine LinearEquiv.ofBijective s ⟨?_, ?_⟩
  · intro a b h
    apply F.eq_of_locally_eq' O ⊤ (fun i => homOfLE (le_top : O i ≤ ⊤)) hO.ge
    intro i
    exact congrFun (congrArg Subtype.val h) i
  · intro x
    have hx : TopCat.Presheaf.IsCompatible F.obj O x.val := x.property
    obtain ⟨y, hy, _⟩ := F.existsUnique_gluing' O ⊤
      (fun i => homOfLE (le_top : O i ≤ ⊤)) hO.ge x.val hx
    exact ⟨y, Subtype.ext (funext hy)⟩

variable (M N : X.Modules)
  (e : ∀ i, Γ(M, O i) ≃ₗ[Γ(X, O i)] Γ(N, O i))
  (d : ∀ i j, Γ(M, O i ⊓ O j) ≃ₗ[Γ(X, O i ⊓ O j)] Γ(N, O i ⊓ O j))
  (hl : ∀ i j x, d i j (modRes M (inf_le_left : O i ⊓ O j ≤ O i) x) =
    modRes N (inf_le_left : O i ⊓ O j ≤ O i) (e i x))
  (hr : ∀ i j x, d i j (modRes M (inf_le_right : O i ⊓ O j ≤ O j) x) =
    modRes N (inf_le_right : O i ⊓ O j ≤ O j) (e j x))

private def compareCompatibleSections :
    compatibleSections O M ≃ₗ[A (X := X)] compatibleSections O N where
  toFun x := ⟨fun i => e i (x.val i), fun i j => by rw [← hl, ← hr, x.property i j]⟩
  invFun y := ⟨fun i => (e i).symm (y.val i), fun i j => by
    apply (d i j).injective
    rw [hl, hr, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact y.property i j⟩
  left_inv x := Subtype.ext (funext fun i => (e i).symm_apply_apply _)
  right_inv y := Subtype.ext (funext fun i => (e i).apply_symm_apply _)
  map_add' x y := Subtype.ext (funext fun i => (e i).map_add _ _)
  map_smul' a x := Subtype.ext (funext fun i => (e i).map_smul (ringRes le_top a) _)

/-- Compatible genuine comparisons of original module sections on an
actual open cover give an isomorphism on the original global sections. -/
def actualZariskiModuleGlobalSectionEquiv (hO : iSup O = ⊤) : Γ(M, ⊤) ≃ₗ[A (X := X)] Γ(N, ⊤) :=
  globalSectionsEquivCompatible O M hO ≪≫ₗ compareCompatibleSections O M N e d hl hr ≪≫ₗ
    (globalSectionsEquivCompatible O N hO).symm

/-- The glued isomorphism restricts to the originally supplied
comparison of genuine sections on every cover open. -/
theorem actualZariskiModuleGlobalSectionEquiv_restrict (hO : iSup O = ⊤) (i : ι) (x : Γ(M, ⊤)) :
    modRes N (le_top : O i ≤ ⊤) (actualZariskiModuleGlobalSectionEquiv O M N e d hl hr hO x) =
      e i (modRes M (le_top : O i ≤ ⊤) x) := by
  let a := globalSectionsEquivCompatible O M hO
  let b := globalSectionsEquivCompatible O N hO
  let c := compareCompatibleSections O M N e d hl hr
  exact congrFun (congrArg Subtype.val (b.apply_symm_apply (c (a x)))) i

end WP.AlgebraicGeometry
