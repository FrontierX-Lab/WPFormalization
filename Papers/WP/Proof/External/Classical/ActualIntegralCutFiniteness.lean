import Papers.WP.Proof.External.Classical.ActualClosedCurveNativeH1Finite
import Papers.WP.Proof.External.Classical.ActualProperIntegralGroundFinite

/-! The cohomology at the two untwisted curves and the untwisted surface. -/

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

set_option maxHeartbeats 1000000 in
-- Comparison through the two underlying sheaves and the affine scalar action.
def nativeSections (M : X.Modules) :
    actualNativeAffineModuleCohomology q M 0 ≃ₗ[K]
      ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤) := by
  let _ := structureHasExt X
  let F := (affineGroundModuleSheafFunctor q).obj M
  let A := (forgetCoefficients (J := Opens.grothendieckTopology X)).obj F
  refine { __ := Sheaf.H.equiv₀ A isTerminalTop, map_smul' := ?_ }
  intro a x
  refine (Sheaf.H.equiv₀_naturality isTerminalTop (coefficientAction F a) x).symm.trans ?_
  rfl

theorem unitSections_finite [IsIntegral X] [IsProper q] :
    Module.Finite K (((affineGroundModuleSheafFunctor q).obj (unit X)).obj.obj (op ⊤)) := by
  let _ := GroundSections.groundAlgebra q
  let _ := properIntegral_ground_finite q
  let B := ((affineGroundModuleSheafFunctor q).obj (unit X)).obj.obj (op ⊤)
  suffices Nonempty (B ≃ₗ[K] Γ(X, ⊤)) by
    obtain ⟨e⟩ := this
    exact Module.Finite.equiv e.symm
  refine ⟨{ toFun := fun x : B => (show Γ(X, ⊤) from x)
            invFun := fun x => (show B from x)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := ?_ }⟩
  intro a x
  have ht : affineGroundConstants q ⊤ = GroundSections.constants q :=
    congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ w) q.appLE_eq_app
  have h := affineGroundModuleSheafFunctor_smul q (unit X) ⊤ a x
  rw [ht] at h
  exact h

/-- A proper integral surface has finite degree-zero cohomology. -/
theorem surfaceFinite_unit [IsIntegral X] [IsProper q]
    (one : Module.Finite K (actualNativeAffineModuleCohomology q (unit X) 1))
    (two : Module.Finite K (actualNativeAffineModuleCohomology q (unit X) 2)) :
    SurfaceFinite q (unit X) := by
  let _ := unitSections_finite q
  exact ⟨Module.Finite.equiv (nativeSections q (unit X)).symm, one, two⟩

theorem proper_noetherian [IsProper q] : AlgebraicGeometry.IsNoetherian X := by
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  exact ⟨⟩

/-- All cohomological input on an integral closed curve follows from its
dimension and the properness of its ambient space. -/
theorem curveFinite_cut [IsProper q] [IsIntegral Y] (f : Y ⟶ X) [IsClosedImmersion f]
    (hd : topologicalKrullDim Y ≤ 1) : CurveFinite q (cutModule f) := by
  let _ := proper_noetherian q
  let _ := proper_noetherian (f ≫ q)
  let _ := unitSections_finite (f ≫ q)
  let e := (nativeSections q (cutModule f)).trans (actualClosedDivisorGroundSectionsEquiv q f)
  exact ⟨Module.Finite.equiv e.symm, closedCurve_nativeH1_finite q f hd,
    closed_curve_nativeH2_zero q f hd (unit Y)⟩

end WP.NefFoundations.NativeCuts
