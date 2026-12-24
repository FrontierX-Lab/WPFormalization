import Papers.WP.Proof.External.Classical.ActualOnePointNefOfCartierSlices

/-! The structure sheaf and two curve sheaves determine all three surface origins. -/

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


section

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    {A B : X.Modules}

private def nativeCohomologyIso (q : X ⟶ Spec (CommRingCat.of K)) (e : A ≅ B) (i : ℕ) :
    actualNativeAffineModuleCohomology q A i ≃ₗ[K] actualNativeAffineModuleCohomology q B i := by
  let _ := structureHasExt X
  let f := (SheafOfModules.toSheaf X.ringCatSheaf).mapIso e
  refine { __ := nativeMap q e.hom i, invFun := nativeMap q e.inv i,
           left_inv := ?_, right_inv := ?_ }
  · intro x
    change Sheaf.H.map f.inv i (Sheaf.H.map f.hom i x) = x
    rw [← Sheaf.H.map_comp_apply, f.hom_inv_id, Sheaf.H.map_id_apply]
  · intro x
    change Sheaf.H.map f.hom i (Sheaf.H.map f.inv i x) = x
    rw [← Sheaf.H.map_comp_apply, f.inv_hom_id, Sheaf.H.map_id_apply]

theorem SurfaceFinite.transfer (h : SurfaceFinite q A) (e : A ≅ B) : SurfaceFinite q B := by
  let _ := h.fin₀
  let _ := h.fin₁
  let _ := h.fin₂
  exact ⟨Module.Finite.equiv (nativeCohomologyIso q e 0),
    Module.Finite.equiv (nativeCohomologyIso q e 1),
    Module.Finite.equiv (nativeCohomologyIso q e 2)⟩

end

variable {K : Type} [Field K] {T : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of K)}
    (L M : T.Modules) {ι κ : Type} (O : ι → T.Opens) (P : κ → T.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (T.ringCatSheaf.over (P j)))

local notation "S" => twistGrid L M O P F G

variable [NoetherianSpace ↥T]
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    {U V : Scheme.{0}}
    [IrreducibleSpace ↥V] [NoetherianSpace ↥V]
    (a : U ⟶ T) [IsClosedImmersion a] (b : V ⟶ T) [IsClosedImmersion b]
    (db : topologicalKrullDim V ≤ 1)

local notation "D" => columnPower L O F 1
local notation "E" => columnPower M P G 1

include hO hP db in
/-- The first negative step uses restriction to the first curve. The second
positive step uses the self-intersection on the second curve. -/
theorem surface_origins_from_unit {Z : SurfacePointCut q}
    (ha : lineDual D ≅ ideal a) (hb : lineDual E ≅ ideal b)
    (yy : CartierPoint b E Z)
    (s : SurfaceFinite q (unit T)) (u : CurveFinite q (cutModule a))
    (v : CurveFinite q (cutModule b)) :
    SurfaceFinite q (S 0 0) ∧ SurfaceFinite q (S 1 0) ∧ SurfaceFinite q (S 0 1) := by
  let e : S 0 0 ≅ unit T := unitSourceIso T (columnPower_zero L O F hO) _ ≪≫
    columnPower_zero M P G hP
  have s₀ := s.transfer e.symm
  have u₀ := u.transfer (mixedTwist_zero L M O P F G hO hP _).symm
  have v₀ := v.transfer (mixedTwist_zero L M O P F G hO hP _).symm
  have hyy := mixedTwist_positive_point L O F M P G hO hP
    (yy.sequence b E P hP (actualFramedLinePower_overFrame M P G 1)) 0 0
  have hz := (mixedTwist_killed L M O P F G b 0 1).nativeH2 b q db
  exact ⟨s₀, (mixedTwist_row L O F M P G hO hP a ha 0 0).surface_backward s₀ u₀,
    (mixedTwist_column L O F M P G hO hP b hb 0 0).surface_forward s₀ (v₀.pointStep hyy hz)⟩

end WP.NefFoundations.NativeCuts
