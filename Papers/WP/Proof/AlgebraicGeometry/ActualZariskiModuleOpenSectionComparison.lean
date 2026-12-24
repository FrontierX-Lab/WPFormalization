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

private abbrev sectionRing (U : X.Opens) := Γ(X, U)
private abbrev ringRes {U V : X.Opens} (h : V ≤ U) := X.presheaf.map (homOfLE h).op
private abbrev modRes (M : X.Modules) {U V : X.Opens} (h : V ≤ U) :=
  openModuleRestriction M h

private theorem ringRes_comp {U V W : X.Opens} (h : V ≤ U) (g : W ≤ V) (a : Γ(X, U)) :
    ringRes g (ringRes h a) = ringRes (g.trans h) a := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem modRes_comp (M : X.Modules) {U V W : X.Opens} (h : V ≤ U) (g : W ≤ V)
    (a : Γ(M, U)) : modRes M g (modRes M h a) = modRes M (g.trans h) a := by
  change M.val.presheaf.map (homOfLE g).op (M.val.presheaf.map (homOfLE h).op a) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem modRes_ground_smul (M : X.Modules) {U V W : X.Opens} (h : V ≤ U)
    (k : W ≤ V) (a : sectionRing U) (x : Γ(M, V)) :
    modRes M k (ringRes h a • x) = ringRes (k.trans h) a • modRes M k x := by
  rw [map_smulₛₗ]
  exact congrArg (· • modRes M k x) (ringRes_comp h k a)

variable {U : X.Opens} (hO : ∀ i, O i ≤ U)

private abbrev coverAction (M : X.Modules) (i : ι) : Module (sectionRing U) Γ(M, O i) :=
  Module.compHom _ (ringRes (hO i)).hom

private def compatibleSections (M : X.Modules) :
    letI (i : ι) := coverAction O hO M i
    Submodule (sectionRing U) (∀ i, Γ(M, O i)) := by
  let (i : ι) := coverAction O hO M i
  exact
    { carrier := {x | ∀ i j,
        modRes M (inf_le_left : O i ⊓ O j ≤ O i) (x i) =
          modRes M (inf_le_right : O i ⊓ O j ≤ O j) (x j)}
      zero_mem' := by intro i j; simp only [Pi.zero_apply, map_zero]
      add_mem' := by
        intro x y hx hy i j
        simp only [Pi.add_apply, map_add, hx i j, hy i j]
      smul_mem' := by
        intro a x hx i j
        change modRes M inf_le_left (ringRes (hO i) a • x i) =
          modRes M inf_le_right (ringRes (hO j) a • x j)
        rw [modRes_ground_smul, modRes_ground_smul, hx i j] }

set_option maxHeartbeats 1000000 in
-- Apply unique gluing in the actual underlying additive sheaf of the module.
private def globalSectionsEquivCompatible (M : X.Modules) (hCover : U ≤ iSup O) :
    Γ(M, U) ≃ₗ[sectionRing U] compatibleSections O hO M := by
  let F : TopCat.Sheaf AddCommGrpCat X.carrier := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  let s : Γ(M, U) →ₗ[sectionRing U] compatibleSections O hO M :=
    { toFun := fun x => ⟨fun i => modRes M (hO i) x, fun i j => by
        rw [modRes_comp, modRes_comp]⟩
      map_add' x y := by
        apply Subtype.ext
        funext i
        exact map_add (modRes M (hO i)) x y
      map_smul' a x := by
        apply Subtype.ext
        funext i
        exact (modRes M (hO i)).map_smulₛₗ a x }
  refine LinearEquiv.ofBijective s ⟨?_, ?_⟩
  · intro a b h
    apply F.eq_of_locally_eq' O U (fun i => homOfLE (hO i)) hCover
    intro i
    exact congrFun (congrArg Subtype.val h) i
  · intro x
    have hx : TopCat.Presheaf.IsCompatible F.obj O x.val := x.property
    obtain ⟨y, hy, _⟩ := F.existsUnique_gluing' O U
      (fun i => homOfLE (hO i)) hCover x.val hx
    exact ⟨y, Subtype.ext (funext hy)⟩

variable (M N : X.Modules)
  (e : ∀ i, Γ(M, O i) ≃ₗ[Γ(X, O i)] Γ(N, O i))
  (d : ∀ i j, Γ(M, O i ⊓ O j) ≃ₗ[Γ(X, O i ⊓ O j)] Γ(N, O i ⊓ O j))
  (hl : ∀ i j x, d i j (modRes M (inf_le_left : O i ⊓ O j ≤ O i) x) =
    modRes N (inf_le_left : O i ⊓ O j ≤ O i) (e i x))
  (hr : ∀ i j x, d i j (modRes M (inf_le_right : O i ⊓ O j ≤ O j) x) =
    modRes N (inf_le_right : O i ⊓ O j ≤ O j) (e j x))

private def compareCompatibleSections :
    compatibleSections O hO M ≃ₗ[sectionRing U] compatibleSections O hO N where
  toFun x := ⟨fun i => e i (x.val i), fun i j => by rw [← hl, ← hr, x.property i j]⟩
  invFun y := ⟨fun i => (e i).symm (y.val i), fun i j => by
    apply (d i j).injective
    rw [hl, hr, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact y.property i j⟩
  left_inv x := Subtype.ext (funext fun i => (e i).symm_apply_apply _)
  right_inv y := Subtype.ext (funext fun i => (e i).apply_symm_apply _)
  map_add' x y := Subtype.ext (funext fun i => (e i).map_add _ _)
  map_smul' a x := Subtype.ext (funext fun i => (e i).map_smul (ringRes (hO i) a) _)

/-- Compatible genuine comparisons on a cover of an original open
give an isomorphism on that actual module of sections. -/
def actualZariskiModuleOpenSectionEquiv (hCover : U ≤ iSup O) :
    Γ(M, U) ≃ₗ[sectionRing U] Γ(N, U) :=
  globalSectionsEquivCompatible O hO M hCover ≪≫ₗ
    compareCompatibleSections O hO M N e d hl hr ≪≫ₗ
      (globalSectionsEquivCompatible O hO N hCover).symm

/-- The glued comparison restricts to the supplied comparison on each
actual original cover open. -/
theorem actualZariskiModuleOpenSectionEquiv_restrict (hCover : U ≤ iSup O)
    (i : ι) (x : Γ(M, U)) :
    modRes N (hO i) (actualZariskiModuleOpenSectionEquiv O hO M N e d hl hr hCover x) =
      e i (modRes M (hO i) x) := by
  let a := globalSectionsEquivCompatible O hO M hCover
  let b := globalSectionsEquivCompatible O hO N hCover
  let c := compareCompatibleSections O hO M N e d hl hr
  exact congrFun (congrArg Subtype.val (b.apply_symm_apply (c (a x)))) i

end WP.AlgebraicGeometry
