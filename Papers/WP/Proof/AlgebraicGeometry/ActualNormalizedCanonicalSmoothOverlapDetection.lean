import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalAffineNodalSmoothOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineMapDetection

/-! A genuine affine chart refinement of a normalized nodal
neighborhood detects line maps on its actual smooth part. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)

variable (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  (G : ∀ y : N e j, ActualRelativeCanonicalModuleFrame (v e j ≫ q) y) (y : N e j)
  (C : ActualNormalizedCanonicalAffineNodalData q e j F G y)

private abbrev O := C.openSet.val
private abbrev R := Γ((O q e j F G y C).toScheme, ⊤)
private abbrev ℓ : Spec (CommRingCat.of (Localization.Away C.generator)) ⟶
    Spec (R q e j F G y C) :=
  Spec.map (CommRingCat.ofHom (algebraMap (R q e j F G y C) (Localization.Away C.generator)))

set_option maxHeartbeats 1600000 in
-- The regular equation is nonzero on the actual integral affine neighborhood.
private theorem overlap_dense : Dense (Set.range (ℓ q e j F G y C)) := by
  let U := (O q e j F G y C).toScheme
  let S := R q e j F G y C
  let l := ℓ q e j F G y C
  let : IsAffine U := C.openSet.property
  let : Nonempty U := ⟨⟨y, C.point_mem⟩⟩
  let : IsIntegral U := isIntegral_of_isOpenImmersion (O q e j F G y C).ι
  let : IsDomain S := inferInstance
  let : Nonempty (Spec S) := ⟨U.isoSpec.hom ⟨y, C.point_mem⟩⟩
  let : IsIntegral (Spec S) := isIntegral_of_isOpenImmersion U.isoSpec.inv
  let : IsOpenImmersion l :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := S) C.generator
  have hNZ : C.generator ≠ 0 := isRegular_iff_ne_zero'.mp C.regular
  have ha : l.opensRange = PrimeSpectrum.basicOpen C.generator :=
    Scheme.Hom.opensRange_localizationAway (R := S) _
  have hne : l.opensRange ≠ ⊥ := fun hb ↦
    hNZ ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp (ha.symm.trans hb)).eq_zero
  have hd : ((l.opensRange : (Spec S).Opens) : Set (Spec S)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun h ↦ hne (SetLike.coe_injective h))
  rw [← Scheme.Hom.coe_opensRange]
  exact l.opensRange.isOpen.dense hd

set_option maxHeartbeats 2000000 in
-- Schematic dominance passes to the actual open chart refinement of the normalized overlap.
/-- On any actual open refinement of the descended nodal chart, maps
between the framed lines are determined by restriction to the genuine
smooth part. -/
theorem actualNormalizedCanonicalAffineNodalData_smoothOverlap_detectsRefinementMaps
    {Z : Scheme.{0}} (g : Z ⟶ Spec (R q e j F G y C)) [IsOpenImmersion g]
    (M P : Z.Modules) (a : unit Z ≅ M) (b : unit Z ≅ P) :
    Function.Injective (fun f : M ⟶ P ↦
      (Scheme.Modules.pullback (pullback.snd (ℓ q e j F G y C) g)).map f) := by
  let U := (O q e j F G y C).toScheme
  let S := R q e j F G y C
  let l := ℓ q e j F G y C
  let p := pullback.snd l g
  let : IsAffine U := C.openSet.property
  let : Nonempty U := ⟨⟨y, C.point_mem⟩⟩
  let : IsIntegral U := isIntegral_of_isOpenImmersion (O q e j F G y C).ι
  let : Nonempty (Spec S) := ⟨U.isoSpec.hom ⟨y, C.point_mem⟩⟩
  let : IsIntegral (Spec S) := isIntegral_of_isOpenImmersion U.isoSpec.inv
  let : QuasiCompact l := inferInstance
  let : IsDominant l := ⟨overlap_dense q e j F G y C⟩
  let : IsSchemeTheoreticallyDominant l := IsSchemeTheoreticallyDominant.of_isDominant l
  let : IsSchemeTheoreticallyDominant p := inferInstance
  let : QuasiCompact p := inferInstance
  let W : Unit → Z.Opens := fun _ ↦ ⊤
  have hW : iSup W = ⊤ := by simp [W]
  exact actualSchematicallyDominant_detects_framedModuleMaps p M P W hW
    (fun i ↦ (unitPullbackIso (W i).ι).symm ≪≫ (Scheme.Modules.pullback (W i).ι).mapIso a)
    (fun i ↦ (unitPullbackIso (W i).ι).symm ≪≫ (Scheme.Modules.pullback (W i).ι).mapIso b)

end WP.AlgebraicGeometry.MarkedCurves
