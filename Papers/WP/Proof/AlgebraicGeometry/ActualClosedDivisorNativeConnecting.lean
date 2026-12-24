import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleCechNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeModuleAdditiveExact
import Papers.WP.Proof.Geometry.ActualGlobalSectionConormal
import Mathlib.Topology.Sheaves.LocallySurjective

/-! A genuine closed divisor gives a ground-linear connecting map
from its actual global functions to the native first cohomology of
its actual ideal module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X D : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
  (d : D ⟶ X)

private abbrev G := affineGroundModuleSheafFunctor q
private abbrev F := forgetCoefficients (A := K) (J := Opens.grothendieckTopology X)
private abbrev P := (Scheme.Modules.pushforward d).obj (unit D)

private def closedDivisorComplex : ShortComplex X.Modules :=
  ShortComplex.mk (inclusion d) (evaluation d) (inclusion_evaluation d)

private abbrev closedDivisorAbComplex : ShortComplex (AdditiveSheaves X) :=
  schemeModuleUnderlyingAbComplex (closedDivisorComplex d)

set_option maxHeartbeats 1650000 in
-- The underlying ideal is the original kernel, and affine opens give all local lifts.
omit [Field K] in
private theorem closedDivisorAbComplex_shortExact [IsClosedImmersion d] :
    (closedDivisorAbComplex d).ShortExact := by
  let C := closedDivisorAbComplex d
  let U := SheafOfModules.toSheaf X.ringCatSheaf
  let _ : U.PreservesZeroMorphisms := schemeModuleToAb_preservesZeroMorphisms X
  let _ : PreservesFiniteLimits U :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf X.ringCatSheaf))
  let hK : IsLimit (KernelFork.ofι (inclusion d) (inclusion_evaluation d)) :=
    kernelIsKernel (evaluation d)
  have hKI : IsLimit (KernelFork.ofι C.f C.zero) := by
    change IsLimit (KernelFork.ofι (U.map (inclusion d))
      (show U.map (inclusion d) ≫ U.map (evaluation d) = 0 from C.zero))
    exact KernelFork.mapIsLimit _ hK U
  have e : Epi C.g := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi C.g).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff C.g.hom).mpr
    intro V t x hx
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (U := V) (x := x) hx
    refine ⟨W, hWV, ?_, hxW⟩
    exact d.app_surjective W hW _
  exact { exact := C.exact_of_f_is_kernel hKI, mono_f := mono_of_isLimit_fork hKI, epi_g := e }

/-- The original ground-linear global restriction to the actual closed
divisor, through the original direct image structure module. -/
def actualClosedDivisorGroundRestriction :
    ((G q).obj (unit X)).obj.obj (op ⊤) →ₗ[K] ((G q).obj (P d)).obj.obj (op ⊤) :=
  (((G q).map (evaluation d)).hom.app (op ⊤)).hom

set_option maxHeartbeats 1800000 in
-- The naturality of the actual Ext connecting map gives the original ground action.
/-- The true native connecting map of the genuine closed divisor
sequence is linear over the original field. -/
def actualClosedDivisorNativeConnecting [IsClosedImmersion d] :
    ((G q).obj (P d)).obj.obj (op ⊤) →ₗ[K] actualNativeAffineModuleCohomology q (ideal d) 1 := by
  let _ := structureHasExt X
  let C := closedDivisorAbComplex d
  let h := closedDivisorAbComplex_shortExact d
  let c := topSectionConnecting C h
  refine { __ := c, map_smul' := ?_ }
  intro a x
  let E₁ : C.X₁ ⟶ C.X₁ := coefficientAction ((G q).obj (ideal d)) a
  let E₂ : C.X₂ ⟶ C.X₂ := coefficientAction ((G q).obj (unit X)) a
  let E₃ : C.X₃ ⟶ C.X₃ := coefficientAction ((G q).obj (P d)) a
  let f := (G q).map (inclusion d)
  let g := (G q).map (evaluation d)
  let e : C ⟶ C := ⟨E₁, E₂, E₃,
    by
      ext V z
      let z' : ((G q).obj (ideal d)).obj.obj V := z
      change (f.hom.app V).hom (a • z') = a • (f.hom.app V).hom z'
      exact (f.hom.app V).hom.map_smul a z',
    by
      ext V z
      let z' : ((G q).obj (unit X)).obj.obj V := z
      change (g.hom.app V).hom (a • z') = a • (g.hom.app V).hom z'
      exact (g.hom.app V).hom.map_smul a z'⟩
  let p := Sheaf.H.equiv₀ C.X₃ (isTerminalTop : IsTerminal (⊤ : X.Opens))
  have h₀ : p.symm (a • x) = Sheaf.H.map E₃ 0 (p.symm x) := by
    apply p.injective
    rw [p.apply_symm_apply]
    have hh := Sheaf.H.equiv₀_naturality (isTerminalTop : IsTerminal (⊤ : X.Opens)) E₃
      (p.symm x)
    exact (hh.symm.trans (congrArg (E₃.hom.app (op ⊤)) (p.apply_symm_apply x))).symm
  change (Sheaf.H.δ h 0 1 rfl) (p.symm (a • x)) =
    Sheaf.H.map E₁ 1 ((Sheaf.H.δ h 0 1 rfl) (p.symm x))
  rw [h₀]
  exact Sheaf.H.δ_naturality 0 1 rfl h h e (p.symm x)

/-- The exact kernel of the native connecting map is the image of
literal global restriction to the original closed divisor. -/
theorem actualClosedDivisorNativeConnecting_ker [IsClosedImmersion d] :
    LinearMap.ker (actualClosedDivisorNativeConnecting q d) =
      LinearMap.range (actualClosedDivisorGroundRestriction q d) := by
  let _ := structureHasExt X
  ext x
  change topSectionConnecting (closedDivisorAbComplex d)
      (closedDivisorAbComplex_shortExact d) x = 0 ↔
    ∃ y, ((closedDivisorAbComplex d).g.hom.app (op ⊤)) y = x
  exact SetLike.ext_iff.mp
    (topSectionConnecting_ker (closedDivisorAbComplex d)
      (closedDivisorAbComplex_shortExact d)) x

set_option maxHeartbeats 1300000 in
-- The actual affine ground scalar acts through the same original closed immersion.
/-- The direct-image top sections of the true closed divisor give
exactly its actual original ground-module global sections. -/
def actualClosedDivisorGroundSectionsEquiv :
    ((G q).obj (P d)).obj.obj (op ⊤) ≃ₗ[K]
      ((G (d ≫ q)).obj (unit D)).obj.obj (op ⊤) := by
  let A := ((G q).obj (P d)).obj.obj (op ⊤)
  let B := ((G (d ≫ q)).obj (unit D)).obj.obj (op ⊤)
  refine
    { toFun := fun x : A ↦ (show B from x)
      invFun := fun x : B ↦ (show A from x)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := ?_ }
  intro k a
  have hGround : d ≫ q = (d ≫ q) ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  have h₁ := affineGroundModuleSheafFunctor_smul q (P d) ⊤ k a
  have h₂ := affineGroundModuleSheafFunctor_smul (d ≫ q) (unit D) ⊤ k (show B from a)
  change (k • a : A) = (k • (show B from a) : B)
  rw [h₁, h₂]
  have h := ConcreteCategory.congr_hom (affineGroundConstants_app q (d ≫ q) d hGround ⊤) k
  change d.app ⊤ (affineGroundConstants q ⊤ k) =
      affineGroundConstants (d ≫ q) (d ⁻¹ᵁ ⊤) (algebraMap K K k) at h
  rw [Algebra.algebraMap_self_apply] at h
  let V : D.Opens := d ⁻¹ᵁ ⊤
  let x : Γ(D, V) := a
  change (d.app ⊤ (affineGroundConstants q ⊤ k) : Γ(D, V)) * x =
    (affineGroundConstants (d ≫ q) V k : Γ(D, V)) * x
  exact congrArg (fun a : Γ(D, V) ↦ a * x) h

set_option maxHeartbeats 1600000 in
-- Rank-nullity applied to the literal linear connecting map bounds the native cohomology.
/-- The true closed divisor's actual section dimension is bounded
above by the true ambient global dimension plus its actual ideal H¹. -/
theorem actualClosedDivisorNativeConnecting_finrank_le [IsClosedImmersion d]
    [Module.Finite K (((G q).obj (unit X)).obj.obj (op ⊤))]
    [Module.Finite K (((G (d ≫ q)).obj (unit D)).obj.obj (op ⊤))]
    [Module.Finite K (actualNativeAffineModuleCohomology q (ideal d) 1)] :
    Module.finrank K (((G (d ≫ q)).obj (unit D)).obj.obj (op ⊤)) ≤
      Module.finrank K (((G q).obj (unit X)).obj.obj (op ⊤)) +
        Module.finrank K (actualNativeAffineModuleCohomology q (ideal d) 1) := by
  let e := actualClosedDivisorGroundSectionsEquiv q d
  let _ : Module.Finite K (((G q).obj (P d)).obj.obj (op ⊤)) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let δ := actualClosedDivisorNativeConnecting q d
  have h := LinearMap.finrank_range_add_finrank_ker δ
  have hr := Submodule.finrank_le (LinearMap.range δ)
  have hk : Module.finrank K (LinearMap.ker δ) ≤
      Module.finrank K (((G q).obj (unit X)).obj.obj (op ⊤)) := by
    rw [actualClosedDivisorNativeConnecting_ker q d]
    exact LinearMap.finrank_range_le (actualClosedDivisorGroundRestriction q d)
  rw [← e.finrank_eq, ← h]
  omega

end WP.AlgebraicGeometry.MarkedCurves
