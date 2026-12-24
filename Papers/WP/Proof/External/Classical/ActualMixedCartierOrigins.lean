import Papers.WP.Proof.External.Classical.ActualMixedCutNativeDuality
import Papers.WP.Proof.External.Classical.ActualSurfaceTwistsFromThreePointCuts

/-! Cartier pullback squares and the positive axis of the mixed grid. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

open CategoryTheory.Limits WP.Geometry.SectionConormal
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K] {X Y : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

/-- A point cut uses an actual Cartier member of the given line and its
Cartier pullback to the curve, including the scheme structure of the points. -/
def CartierPoint (a : Y ⟶ X) (L : X.Modules) (C : SurfacePointCut q) : Prop :=
  ∃ (D : Scheme.{0}) (v : D ⟶ X) (u : C.terminal ⟶ Y) (w : C.terminal ⟶ D),
    IsClosedImmersion v ∧ IsClosedImmersion u ∧ IsPullback u w a v ∧ u ≫ a = C.i ∧
      CartierEquations v ∧ CartierEquations u ∧ Nonempty (lineDual L ≅ ideal v)

/-- The ideal equality is computed from the Cartesian square. -/
theorem CartierPoint.sequence (a : Y ⟶ X) [IsClosedImmersion a]
    (L : X.Modules) {ι : Type} (O : ι → X.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    {C : SurfacePointCut q} (h : CartierPoint a L C) :
    RestrictionSequence (homSheaf X L (cutModule a)) (cutModule a) (pointSheaf C) := by
  obtain ⟨D, v, u, w, hv, hu, H, hC, ev, eu, ⟨e⟩⟩ := h
  apply closed_cartier_point_sequence a L O hO F v ev e C u eu w hC H.w
  rw [← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion v a

/-- Finite native H⁰ gives finite sections on every isomorphic module. -/
theorem SurfaceFinite.sections {M N : X.Modules} (h : SurfaceFinite q M) (e : M ≅ N) :
    Module.Finite K (((affineGroundModuleSheafFunctor q).obj N).obj.obj (op ⊤)) := by
  let _ := structureHasExt X
  let F := (affineGroundModuleSheafFunctor q).obj M
  let A := (forgetCoefficients (J := Opens.grothendieckTopology X)).obj F
  let E : actualNativeAffineModuleCohomology q M 0 ≃ₗ[K] F.obj.obj (op ⊤) := by
    refine { __ := Sheaf.H.equiv₀ A isTerminalTop, map_smul' := ?_ }
    intro a x
    refine (Sheaf.H.equiv₀_naturality isTerminalTop (coefficientAction F a) x).symm.trans ?_
    rfl
  let C := (affineGroundModuleSheafFunctor q).mapIso e
  let D := (sheafToPresheaf _ _).mapIso C
  let _ := h.fin₀
  exact Module.Finite.equiv (E.trans (D.app (op ⊤)).toLinearEquiv)

/-- The zero row determines the finiteness needed by negative twist vanishing. -/
theorem twistGrid_axis_finite (L M : X.Modules) {ι κ : Type}
    (O : ι → X.Opens) (P : κ → X.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (P j)))
    (hO : iSup O = ⊤) (j : ℕ) (h : SurfaceFinite q (twistGrid L M O P F G 0 j)) :
    Module.Finite K
      (((affineGroundModuleSheafFunctor q).obj (columnPower M P G j)).obj.obj (op ⊤)) :=
  h.sections (unitSourceIso X (columnPower_zero L O F hO) (columnPower M P G j))

end WP.NefFoundations.NativeCuts
