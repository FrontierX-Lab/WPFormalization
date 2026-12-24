import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePrimeSpecializationReduced
import Papers.WP.Proof.AlgebraicGeometry.ActualJointInjectionFromPrimeQuotients
import Papers.WP.Proof.AlgebraicGeometry.ActualPrimeTensorCoverDetection

/-! Schematic dominance on locally Noetherian test schemes, including infinitesimal tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y S : Scheme.{0}} [IsLocallyNoetherian S]
    (f : X ⟶ Y) (g : Y ⟶ S) [Surjective f] [Flat (f ≫ g)]
    [Flat g] [GeometricallyReduced g]

set_option maxRecDepth 2600 in
set_option maxHeartbeats 2300000 in
-- The affine charts induce dependent families of scalar restrictions.
private theorem detect_over_affine (U : S.affineOpens) (V : Y.affineOpens)
    (hV : V.val ≤ g ⁻¹ᵁ U.val) : Function.Injective (f.app V.val) := by
  let R := Γ(S, U.val)
  let A := Γ(Y, V.val)
  let I := {W : X.affineOpens // W.val ≤ f ⁻¹ᵁ V.val}
  let B (i : I) := Γ(X, i.val.val)
  let e (i : I) : i.val.val ≤ (f ≫ g) ⁻¹ᵁ U.val :=
    i.property.trans ((Opens.map f.base).map (homOfLE hV)).le
  let _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  let _ : Algebra R A := (g.appLE _ _ hV).hom.toAlgebra
  let _ : ∀ i, Algebra R (B i) := fun i => ((f ≫ g).appLE _ _ (e i)).hom.toAlgebra
  let _ : ∀ i, Module.Flat R (B i) := fun i =>
    (f ≫ g).flat_appLE U.property i.val.property (e i)
  let d (i : I) : A →ₐ[R] B i :=
    { (f.appLE _ _ i.property).hom with
      commutes' := fun r => congrArg (fun t : R ⟶ B i => t r)
        (Scheme.Hom.appLE_comp_appLE f g _ _ _ hV i.property) }
  have red (p : PrimeSpectrum R) : _root_.IsReduced (A ⧸ p.asIdeal.map (algebraMap R A)) :=
    actualAffinePrimeSpecialization_reduced g U.property.fromSpec V.property.fromSpec
      (IsAffineOpen.SpecMap_appLE_fromSpec g U.property V.property hV) p
  intro a b hab
  apply actualJointInjection_of_primeQuotients (fun i => (d i).toLinearMap)
  · intro p x hx
    refine actualPrimeTensorCover_detection d ?_ p.asIdeal (red p) x hx
    intro q
    obtain ⟨i, z, hz⟩ := actualAffineCover_of_surjective f V q
    exact ⟨i, z, congrArg PrimeSpectrum.asIdeal hz⟩
  · intro i
    change f.appLE V.val i.val.val i.property a = f.appLE V.val i.val.val i.property b
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, CommRingCat.comp_apply, hab]

include g

set_option maxHeartbeats 1700000 in
-- Check the affine cover and the kernel sheaf on the same test opens.
/-- A quasi-compact surjective map between flat families is schematically dominant
if the target family has geometrically reduced fibres. No reducedness of the
locally Noetherian base is required. -/
theorem actualFlatSurjective_schematicDominance [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f := by
  let C := Y.isBasis_affineOpens.isOpenCover_mem_and_le
    (S.isBasis_affineOpens.isOpenCover.comap g.base.hom)
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top (fun i => ⟨_, by exact i.2.1⟩) C ?_⟩
  rintro ⟨⟨V, ⟨U, hU⟩⟩, hV, hVU : V ≤ g ⁻¹ᵁ U⟩
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  exact (RingHom.injective_iff_ker_eq_bot _).mp
    (detect_over_affine f g ⟨U, hU⟩ ⟨V, hV⟩ hVU)

end WP.AlgebraicGeometry.MarkedCurves
