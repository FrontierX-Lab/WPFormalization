import Papers.WP.Proof.External.Classical.ActualClosedDirectImageH1
import Papers.WP.Proof.External.Classical.ActualSurfaceOriginsFromUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualProperReducedCurveNativeH1

/-! The pushed curve has finite first cohomology over its actual ground field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


open WP.Geometry

variable {K : Type} [Field K] {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X)

private abbrev groundAb (k : K) :=
  coefficientAction (structureModuleSheaf Y (GroundSections.constants (f ≫ q)).hom) k

private abbrev ambientAb (k : K) :=
  coefficientAction ((affineGroundModuleSheafFunctor q).obj (cutModule f)) k

set_option maxHeartbeats 1300000 in
-- Identify the coefficient action on every open, including the empty preimage.
private theorem ground_eq (k : K) : (closedPush f).map (groundAb q f k) = ambientAb q f k := by
  ext V s
  let U := V.unop
  let W := f ⁻¹ᵁ U
  have hGround : f ≫ q = (f ≫ q) ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  have h := ConcreteCategory.congr_hom (affineGroundConstants_app q (f ≫ q) f hGround U) k
  change f.app U (affineGroundConstants q U k) =
    affineGroundConstants (f ≫ q) W (algebraMap K K k) at h
  rw [Algebra.algebraMap_self_apply] at h
  have ht : affineGroundConstants (f ≫ q) ⊤ = GroundSections.constants (f ≫ q) :=
    congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ w) (f ≫ q).appLE_eq_app
  have hr := affineGroundConstants_restrict (f ≫ q) (show W ≤ ⊤ from le_top)
  rw [ht] at hr
  let z : Γ(Y, W) := s
  let x : ((affineGroundModuleSheafFunctor q).obj (cutModule f)).obj.obj (op U) := s
  refine Eq.trans ?_ (affineGroundModuleSheafFunctor_smul q (cutModule f) U k x).symm
  change Y.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
    (GroundSections.constants (f ≫ q) k) * z = f.app U (affineGroundConstants q U k) * z
  rw [h]
  exact congrArg (· * z) (ConcreteCategory.congr_hom hr k)

/-- The direct image preserves native first cohomology as a linear space over
the original field, independently of any projective embedding of the curve. -/
theorem closedImage_nativeH1_linear [IsClosedImmersion f] [CompactSpace X] :
    Nonempty (nativeStructureCohomology (f ≫ q) 1 ≃ₗ[K]
      actualNativeAffineModuleCohomology q (cutModule f) 1) := by
  let _ := structureHasExt X
  let _ := structureHasExt Y
  obtain ⟨a, ha, hn⟩ := closedImage_nativeH1 f (structureAb Y)
  refine ⟨{ __ := AddEquiv.ofBijective a ha, map_smul' := ?_ }⟩
  intro k x
  change a (Sheaf.H.map (groundAb q f k) 1 x) = Sheaf.H.map (ambientAb q f k) 1 (a x)
  exact (hn (groundAb q f k) x).trans (congrArg (fun g : (closedPush f).obj (structureAb Y) ⟶
    (closedPush f).obj (structureAb Y) => Sheaf.H.map g 1 (a x)) (ground_eq q f k))

/-- Finiteness requires no extra hypothesis on the pushed sheaf. -/
theorem closedCurve_nativeH1_finite [IsClosedImmersion f] [IsProper q] [IsReduced Y]
    [CompactSpace X]
    (hd : topologicalKrullDim Y ≤ 1) :
    Module.Finite K (actualNativeAffineModuleCohomology q (cutModule f) 1) := by
  let _ := actualProperReducedCurve_nativeH1_finite (f ≫ q) hd
  obtain ⟨e⟩ := closedImage_nativeH1_linear q f
  exact Module.Finite.equiv e

end WP.NefFoundations.NativeCuts
