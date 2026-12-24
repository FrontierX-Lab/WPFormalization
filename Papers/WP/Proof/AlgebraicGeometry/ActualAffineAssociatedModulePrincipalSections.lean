import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOpenModuleLocalization
import Mathlib.RingTheory.Localization.BaseChange

/-! Sections of the module associated to an actual affine open compute
by its original principal-open localization, with exact restrictions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (M : ModuleCat Γ(X, U))

private abbrev B := Γ(X, U)
private abbrev j := hU.fromSpec
private abbrev ringRes {W V : X.Opens} (h : V ≤ W) := X.presheaf.map (homOfLE h).op

/-- The module associated to the original affine section-module, read
as a sheaf on the actual ambient source through its literal open immersion. -/
def actualAffineAssociatedModule : X.Modules :=
  (Scheme.Modules.pushforward (j hU)).obj (tilde M)

private abbrev N := actualAffineAssociatedModule hU M
private abbrev D (W : X.Opens) := (j hU) ⁻¹ᵁ W
private abbrev resAlgebra {W : X.Opens} (h : W ≤ U) : Algebra (B (U := U)) Γ(X, W) :=
  (ringRes h).hom.toAlgebra

private theorem literalRingAction {W : X.Opens} (h : W ≤ U) :
    ringRes h ≫ (j hU).app W = (Scheme.ΓSpecIso (B (U := U))).inv ≫
      (Spec (B (U := U))).presheaf.map (D hU W).leTop.op := by
  rw [(j hU).naturality (homOfLE h).op, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  rfl

private def scalarComparison {W : X.Opens} (h : W ≤ U) :
    letI := Module.compHom Γ(N hU M, W) (ringRes h).hom
    Γ(tilde M, D hU W) ≃ₗ[B (U := U)] Γ(N hU M, W) := by
  let : Module (B (U := U)) Γ(N hU M, W) :=
    Module.compHom Γ(N hU M, W) (ringRes h).hom
  refine { AddEquiv.refl _ with map_smul' := ?_ }
  intro a z
  change a • z = (j hU).app W (ringRes h a) • z
  rw [Scheme.Modules.smul_Spec_def]
  exact congrArg (· • z) (ConcreteCategory.congr_hom (literalRingAction hU h) a).symm

private def initialSections {W : X.Opens} (h : W ≤ U) :
    letI := Module.compHom Γ(N hU M, W) (ringRes h).hom
    M →ₗ[B (U := U)] Γ(N hU M, W) := by
  let : Module (B (U := U)) Γ(N hU M, W) :=
    Module.compHom Γ(N hU M, W) (ringRes h).hom
  exact (scalarComparison hU M h).toLinearMap.comp (tilde.toOpen M (D hU W)).hom

set_option maxHeartbeats 730000 in
-- Use the exact affine image of the original principal open.
private theorem initialSections_localizes (a : B (U := U)) :
    letI := Module.compHom Γ(N hU M, X.basicOpen a) (ringRes (X.basicOpen_le a)).hom
    IsLocalizedModule.Away a (initialSections hU M (X.basicOpen_le a)) := by
  let : Module (B (U := U)) Γ(N hU M, X.basicOpen a) :=
    Module.compHom Γ(N hU M, X.basicOpen a) (ringRes (X.basicOpen_le a)).hom
  let : IsLocalizedModule.Away a (tilde.toOpen M (D hU (X.basicOpen a))).hom := by
    change IsLocalizedModule.Away a (tilde.toOpen M ((j hU) ⁻¹ᵁ X.basicOpen a)).hom
    rw [hU.fromSpec_preimage_basicOpen]
    infer_instance
  exact IsLocalizedModule.of_linearEquiv (.powers a) (tilde.toOpen M (D hU (X.basicOpen a))).hom
    (scalarComparison hU M (X.basicOpen_le a))

/-- Sections on an original principal open of the actual chart are the
literal coefficient extension of its original affine module. -/
def actualAffineAssociatedModulePrincipalSectionsEquiv (a : B (U := U)) :
    letI := resAlgebra (X.basicOpen_le a)
    Γ(X, X.basicOpen a) ⊗[B (U := U)] M ≃ₗ[Γ(X, X.basicOpen a)] Γ(N hU M, X.basicOpen a) := by
  let W := X.basicOpen a
  letI := resAlgebra (X.basicOpen_le a)
  let : Module (B (U := U)) Γ(N hU M, W) :=
    Module.compHom Γ(N hU M, W) (ringRes (X.basicOpen_le a)).hom
  let : IsScalarTower (B (U := U)) Γ(X, W) Γ(N hU M, W) :=
    IsScalarTower.of_compHom _ _ _
  let : IsLocalization.Away a Γ(X, W) :=
    hU.isLocalization_of_eq_basicOpen a (homOfLE (X.basicOpen_le a)) rfl
  let := initialSections_localizes hU M a
  exact (IsLocalizedModule.isBaseChange (.powers a) Γ(X, W)
    (initialSections hU M (X.basicOpen_le a))).equiv

/-- The principal-open comparison sends a generator to its actual
associated-module section, multiplied by the original coefficient. -/
theorem actualAffineAssociatedModulePrincipalSectionsEquiv_tmul (a : B (U := U))
    (s : Γ(X, X.basicOpen a)) (m : M) :
    letI := resAlgebra (X.basicOpen_le a)
    actualAffineAssociatedModulePrincipalSectionsEquiv hU M a (s ⊗ₜ[B (U := U)] m) =
      s • initialSections hU M (X.basicOpen_le a) m := rfl

/-- The whole original affine chart recovers the original module via its
actual associated-module sections, preserving the original scalar action. -/
def actualAffineAssociatedModuleTopSectionsEquiv :
    M ≃ₗ[B (U := U)] Γ(N hU M, U) := by
  let e : M ≃ₗ[B (U := U)] Γ(tilde M, (⊤ : (Spec (B (U := U))).Opens)) :=
    (asIso (tilde.toOpen M ⊤)).toLinearEquiv
  let d := ((modulesSpecToSheaf.obj (tilde M)).obj.mapIso
    (eqToIso hU.fromSpec_preimage_self).op).toLinearEquiv
  let E : M ≃ₗ[B (U := U)] Γ(tilde M, D hU U) := e.trans d
  refine { E.toAddEquiv with map_smul' := ?_ }
  intro a z
  have hr : ringRes (le_refl U) a = a := by
    change X.presheaf.map (𝟙 (op U)) a = a
    rw [X.presheaf.map_id, ConcreteCategory.id_apply]
  change E (a • z) = (j hU).app U a • E z
  have hz := E.map_smul a z
  rw [Scheme.Modules.smul_Spec_def] at hz
  have hs := ConcreteCategory.congr_hom (literalRingAction hU (le_refl U)) a
  change (j hU).app U (ringRes (le_refl U) a) =
    ((Spec (B (U := U))).presheaf.map (D hU U).leTop.op)
      ((Scheme.ΓSpecIso (B (U := U))).inv a) at hs
  rw [hr] at hs
  rwa [← hs] at hz

private theorem initialSections_restrict {W V : X.Opens} (h : W ≤ U) (k : V ≤ W) (m : M) :
    openModuleRestriction (N hU M) k (initialSections hU M h m) =
      initialSections hU M (k.trans h) m := by
  let u := (Opens.map (j hU).base).map (homOfLE k)
  change (tilde M).presheaf.map u.op (tilde.toOpen M (D hU W) m) =
    tilde.toOpen M (D hU V) m
  exact ConcreteCategory.congr_hom (tilde.toOpen_res M (D hU W) (D hU V) u) m

/-- The actual restriction of a principal section corresponds to the
literal restriction of its coefficient and the same original module element. -/
theorem actualAffineAssociatedModulePrincipalSectionsEquiv_restrict_tmul
    {a b : B (U := U)} (k : X.basicOpen b ≤ X.basicOpen a)
    (s : Γ(X, X.basicOpen a)) (m : M) :
    letI := resAlgebra (X.basicOpen_le a)
    letI := resAlgebra (X.basicOpen_le b)
    openModuleRestriction (N hU M) k
      (actualAffineAssociatedModulePrincipalSectionsEquiv hU M a (s ⊗ₜ[B (U := U)] m)) =
        actualAffineAssociatedModulePrincipalSectionsEquiv hU M b
          ((ringRes k s) ⊗ₜ[B (U := U)] m) := by
  rw [actualAffineAssociatedModulePrincipalSectionsEquiv_tmul,
    actualAffineAssociatedModulePrincipalSectionsEquiv_tmul,
    map_smulₛₗ, initialSections_restrict]

/-- The original affine module section restricts to its principal-open
tensor with original coefficient one. -/
theorem actualAffineAssociatedModuleTopSectionsEquiv_restrict
    (a : B (U := U)) (m : M) :
    letI := resAlgebra (X.basicOpen_le a)
    openModuleRestriction (N hU M) (X.basicOpen_le a)
      (actualAffineAssociatedModuleTopSectionsEquiv hU M m) =
      actualAffineAssociatedModulePrincipalSectionsEquiv hU M a
        ((1 : Γ(X, X.basicOpen a)) ⊗ₜ[B (U := U)] m) := by
  let := resAlgebra (X.basicOpen_le a)
  rw [actualAffineAssociatedModulePrincipalSectionsEquiv_tmul, one_smul]
  let W := D hU (X.basicOpen a)
  let h := (Opens.map (j hU).base).map (homOfLE (X.basicOpen_le a))
  let F := (modulesSpecToSheaf.obj (tilde M)).obj
  let c := (eqToHom hU.fromSpec_preimage_self).op
  change F.map h.op (F.map c (tilde.toOpen M ⊤ m)) = tilde.toOpen M W m
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  have e : c ≫ h.op = W.leTop.op := Subsingleton.elim _ _
  rw [e]
  exact ConcreteCategory.congr_hom (tilde.toOpen_res M ⊤ W W.leTop) m

end WP.AlgebraicGeometry.MarkedCurves
