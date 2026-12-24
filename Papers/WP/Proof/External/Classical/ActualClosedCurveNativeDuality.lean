import Papers.WP.Proof.External.Classical.ActualNativeDirectImageH1Vanishing
import Papers.WP.Proof.External.Classical.ActualClosedCurveSupportH2
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalHomLaurentDual
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist
import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalUnitSectionPullback

/-!
# Native curve vanishing on the original ambient scheme

Closed immersion is faithful on module maps. Thus the one-sided
duality of prestable field fibres passes to their direct images, without
assuming a separate duality theorem on the ambient surface.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.Prestable WP.Geometry.ModuleHomSheaf.Gluing
open WP.AlgebraicGeometry

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (i : Y ⟶ X) [IsClosedImmersion i]

/-- An equality of pushed maps is already an equality on the curve.
Every open of the embedded curve comes from an ambient open. -/
theorem closed_pushforward_injective (M N : Y.Modules) :
    Function.Injective (fun f : M ⟶ N => (Scheme.Modules.pushforward i).map f) := by
  intro f g h
  have hall (U : Y.Opens) : Scheme.Modules.Hom.app f U = Scheme.Modules.Hom.app g U := by
    obtain ⟨V, hv, he⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp U.isOpen
    let W : X.Opens := ⟨V, hv⟩
    have e : i ⁻¹ᵁ W = U := Opens.ext he
    rw [← e, ← Scheme.Modules.pushforward_map_app, ← Scheme.Modules.pushforward_map_app]
    exact congrArg (fun k => Scheme.Modules.Hom.app k W) h
  ext U x
  exact congrArg (fun k => k x) (hall U)

/-- The ordinary section test on the direct image of a curve line.
The domain of test maps is the direct image of the structure module. -/
theorem closed_pushforward_nativeH0_zero (M : Y.Modules)
    (h : Subsingleton ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Scheme.Modules.pushforward i).obj M)) :
    Subsingleton (actualNativeAffineModuleCohomology q
      ((Scheme.Modules.pushforward i).obj M) 0) := by
  let _ := structureHasExt X
  have hu := (closed_pushforward_injective i (SheafOfModules.unit Y.ringCatSheaf) M).subsingleton
  have hz := (actualGlobalUnitSectionEquiv M).subsingleton_congr.mp hu
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj ((Scheme.Modules.pushforward i).obj M)
  exact (Sheaf.H.equiv₀ F isTerminalTop).toEquiv.subsingleton_congr.mpr hz

/-- The curve duality test needed in the Y-coordinate of the surface
grid. The canonical sheaf and line are pushed along the same immersion. -/
theorem closed_pushforward_nativeH1_zero [IsAlgClosed K] [CharZero K]
    [CompactSpace X] [Y.IsSeparated] [IsReduced Y] {g : ℕ}
    (P : PrestableFieldFibre (i ≫ q) g)
    (C : ∀ y : Y, ActualRelativeCanonicalModuleFrame (i ≫ q) y)
    (M : Y.Modules) [M.IsQuasicoherent] {ι : Type} (W : ι → Y.Opens)
    (E : ∀ j, M.over (W j) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (W j)))
    (hW : iSup W = ⊤)
    (h : Subsingleton ((Scheme.Modules.pushforward i).obj M ⟶
      (Scheme.Modules.pushforward i).obj (actualCanonicalModuleAtlasLine C))) :
    Subsingleton (actualNativeAffineModuleCohomology q
      ((Scheme.Modules.pushforward i).obj M) 1) := by
  have hm := (closed_pushforward_injective i M (actualCanonicalModuleAtlasLine C)).subsingleton
  apply pushforward_module_nativeH1_zero i q M
  apply actualPrestableCanonicalHomSubsingleton_nativeH1 (i ≫ q) P C M W E hW
  exact (globalHomEquiv Y M (actualCanonicalModuleAtlasLine C)).subsingleton_congr.mpr hm

end WP.NefFoundations.NativeCuts
