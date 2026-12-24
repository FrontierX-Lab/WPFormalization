import Papers.WP.Proof.External.Classical.ActualNativeModuleCutCohomology

/-!
# Native cohomology of the direct image of an actual point scheme

The ground action in degree zero agrees with the coordinate algebra.
The coordinate algebra includes the multiplicities of nonreduced points.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

/-- The structure module pushed from the actual finite closed subscheme. -/
abbrev pointSheaf (C : SurfacePointCut q) : X.Modules :=
  (Scheme.Modules.pushforward C.i).obj (SheafOfModules.unit C.terminal.ringCatSheaf)

set_option maxHeartbeats 1000000 in
-- The ground action is identified through two underlying sheaf functors.
private def nativeGlobal (q : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules) :
    actualNativeAffineModuleCohomology q M 0 ≃ₗ[K]
      ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤) := by
  let _ := structureHasExt X
  let F := (affineGroundModuleSheafFunctor q).obj M
  let A := (forgetCoefficients (J := Opens.grothendieckTopology X)).obj F
  refine { __ := Sheaf.H.equiv₀ A isTerminalTop, map_smul' := ?_ }
  intro a x
  refine (Sheaf.H.equiv₀_naturality isTerminalTop (coefficientAction F a) x).symm.trans ?_
  rfl

/-- The actual direct image H⁰ is the point coordinate algebra with its
original scalar structure. -/
def nativePointFunctions (C : SurfacePointCut q) :
    actualNativeAffineModuleCohomology q (pointSheaf C) 0 ≃ₗ[K] C.functions := by
  let p := C.i ≫ q
  let Z := C.terminal
  let M := SheafOfModules.unit Z.ringCatSheaf
  let B := ((affineGroundModuleSheafFunctor p).obj M).obj.obj (op ⊤)
  refine (nativeGlobal q (pointSheaf C)) ≪≫ₗ actualClosedDivisorGroundSectionsEquiv q C.i ≪≫ₗ ?_
  refine { toFun := fun x : B => (show C.functions from x)
           invFun := fun x : C.functions => (show B from x)
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_add' := fun _ _ => rfl
           map_smul' := ?_ }
  intro a x
  have ht : affineGroundConstants p ⊤ = affineGroundConstantsTop p :=
    congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ w) p.appLE_eq_app
  have h := affineGroundModuleSheafFunctor_smul p M ⊤ a x
  rw [ht] at h
  exact h

end WP.NefFoundations.NativeCuts
