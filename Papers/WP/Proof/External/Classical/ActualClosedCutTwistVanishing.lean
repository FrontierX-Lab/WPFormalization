import Papers.WP.Proof.External.Classical.ActualMixedGridOriginSequences
import Papers.WP.Proof.External.Classical.ActualClosedCurveNativeDuality

/-!
# Vanishing for module sheaves annihilated by the closed ideal

The closed-immersion ideal kills every internal Hom into a module that
it kills. This suffices for the degree-zero test and support bound on
degree two, without a projection formula.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

variable {Y X : Scheme.{0}} (a : Y ⟶ X)

local notation "ρ" => WP.Geometry.SectionConormal.evaluation a

/-- The actual kernel on functions kills every local section. -/
def KilledByCut (N : X.Modules) : Prop :=
  ∀ (U : X.Opens) (r : Γ(X, U)), Scheme.Modules.Hom.app ρ U r = 0 →
    ∀ t : Γ(N, U), r • t = 0

/-- The structure module pushed from the closed subscheme is so annihilated. -/
theorem cutModule_killed : KilledByCut a (cutModule a) := by
  intro U r h t
  change a.app U r = (0 : Γ(Y, a ⁻¹ᵁ U)) at h
  change a.app U r * (show Γ(Y, a ⁻¹ᵁ U) from t) = 0
  rw [h, zero_mul]

/-- Annihilation is inherited by internal Hom into the given target. -/
theorem KilledByCut.hom {N : X.Modules} (h : KilledByCut a N) (D : X.Modules) :
    KilledByCut a (WP.Geometry.ModuleHomSheaf.homSheaf X D N) := by
  intro U r hr t
  change r • (show WP.Geometry.ModuleHomSheaf.HomSection X D N U from t) = 0
  ext V x
  rw [WP.Geometry.ModuleHomSheaf.smul_app]
  have hh : Scheme.Modules.Hom.app ρ V.unop.left (X.presheaf.map V.unop.hom.op r) = 0 := by
    refine (PresheafOfModules.naturality_apply (ρ).val V.unop.hom.op r).trans ?_
    change (cutModule a).val.map V.unop.hom.op (Scheme.Modules.Hom.app ρ U r) = 0
    rw [hr, map_zero]
  exact h _ _ hh _

variable {K : Type} [Field K] (q : X ⟶ Spec (CommRingCat.of K)) [IsClosedImmersion a]

/-- Every global section on a module killed by the ideal factors through
the structure module of the closed curve. -/
theorem KilledByCut.desc {N : X.Modules} (h : KilledByCut a N) (f : unit X ⟶ N) :
    ∃ g : cutModule a ⟶ N, ρ ≫ g = f := by
  have he : Epi ρ := by
    let T := SheafOfModules.toSheaf X.ringCatSheaf
    apply Functor.epi_of_epi_map T
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi (T.map ρ)).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro V t x hx
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (U := V) (x := x) hx
    exact ⟨W, hWV, a.app_surjective W hW _, hxW⟩
  have hz : inclusion a ≫ f = 0 := by
    apply schemeHom_ext_apply
    intro U z
    rw [schemeHom_comp_apply]
    let r : Γ(X, U) := Scheme.Modules.Hom.app (inclusion a) U z
    have hr : Scheme.Modules.Hom.app ρ U r = 0 := by
      refine (schemeHom_comp_apply (inclusion a) ρ U z).symm.trans ?_
      rw [inclusion_evaluation]
      rfl
    let T : Γ(unit X, U) →ₗ[Γ(X, U)] Γ(N, U) := (f.val.app (op U)).hom
    change T r = 0
    have heq : (show Γ(unit X, U) from r) = r • (show Γ(unit X, U) from (1 : Γ(X, U))) :=
      (mul_one r).symm
    exact (congrArg T heq).trans ((T.map_smul _ _).trans (h U r hr _))
  let E := Abelian.epiIsCokernelOfKernel _ (kernelIsKernel ρ)
  obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' E f hz
  exact ⟨g, hg⟩

/-- Actual ambient degree-zero vanishing follows from the intrinsic curve test. -/
theorem KilledByCut.nativeH0 {N : X.Modules} (h : KilledByCut a N)
    (hz : Subsingleton (cutModule a ⟶ N)) :
    Subsingleton (actualNativeAffineModuleCohomology q N 0) := by
  let _ := structureHasExt X
  have hu : Subsingleton (unit X ⟶ N) := by
    refine ⟨fun f g => ?_⟩
    obtain ⟨u, rfl⟩ := h.desc a f
    obtain ⟨v, rfl⟩ := h.desc a g
    rw [hz.elim u v]
  have hs := (actualGlobalUnitSectionEquiv N).subsingleton_congr.mp hu
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj N
  exact (Sheaf.H.equiv₀ F isTerminalTop).toEquiv.subsingleton_congr.mpr hs

/-- Degree two vanishes on every such module, including both mixed twists. -/
theorem KilledByCut.nativeH2 [IrreducibleSpace ↥Y] [NoetherianSpace ↥Y]
    [NoetherianSpace ↥X] (hd : topologicalKrullDim Y ≤ 1) {N : X.Modules}
    (h : KilledByCut a N) :
    Subsingleton (actualNativeAffineModuleCohomology q N 2) := by
  let _ := structureHasExt X
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj N
  apply curve_support_nativeH2_zero F a.isClosedEmbedding.isClosed_range
    (closed_curve_complements a hd)
  intro W hw
  have he : Scheme.Modules.Hom.app ρ W (1 : Γ(X, W)) = 0 := by
    let D := (SheafOfModules.toSheaf Y.ringCatSheaf).obj (unit Y)
    apply TopCat.Presheaf.IsSheaf.section_ext D.property (U := op (a ⁻¹ᵁ W))
    intro y hy
    exact (hw (a y) hy ⟨y, rfl⟩).elim
  have hzero (t : Γ(N, W)) : t = 0 := (one_smul Γ(X, W) t).symm.trans (h W 1 he t)
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

end WP.NefFoundations.NativeCuts
