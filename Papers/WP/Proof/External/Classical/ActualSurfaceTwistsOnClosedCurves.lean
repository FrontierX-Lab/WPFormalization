import Papers.WP.Proof.External.Classical.ActualClosedCurveNativeDuality
import Papers.WP.Proof.External.Classical.ActualSurfaceTwistsFromSchemeModules

/-!
# The surface argument with restrictions to the actual embedded curves

All ambient curve H² groups vanish by the dimension of their support.
The H⁰ and dual H¹ tests follow from the ordinary structure module and
the prestable canonical module, respectively.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.Prestable
open WP.AlgebraicGeometry

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {T : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of K)}

variable (L M : T.Modules) {ι κ : Type} (O : ι → T.Opens) (P : κ → T.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (T.ringCatSheaf.over (P j)))

variable [IsIntegral T] [IsNoetherian T] [T.IsSeparated]
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (ho : ∀ i, IsAffineOpen (O i)) (hp : ∀ j, IsAffineOpen (P j))
    (hf : ∀ j, Module.Finite K
      (((affineGroundModuleSheafFunctor q).obj (columnPower M P G j)).obj.obj (op ⊤)))
    (t : SheafOfModules.unit T.ringCatSheaf ⟶ L) (ht : t ≠ 0)
    (y : Spec (CommRingCat.of K) ⟶ T) (hy : (Scheme.Modules.pullback y).map t = 0)


variable {U V : Scheme.{0}} [IrreducibleSpace ↥U] [NoetherianSpace ↥U]
    [IrreducibleSpace ↥V] [NoetherianSpace ↥V] [IsReduced V] [V.IsSeparated]
    [IsAlgClosed K] [CharZero K]
    (a : U ⟶ T) [IsClosedImmersion a] (b : V ⟶ T) [IsClosedImmersion b]
    (da : topologicalKrullDim U ≤ 1) (db : topologicalKrullDim V ≤ 1)
    {g : ℕ} (pv : PrestableFieldFibre (b ≫ q) g)
    (C : ∀ z : V, ActualRelativeCanonicalModuleFrame (b ≫ q) z)
    (A : ℕ → ℕ → U.Modules) (B : ℕ → ℕ → V.Modules)

local notation "S" => twistGrid L M O P F G
local notation "R" => Functor.obj (Scheme.Modules.pushforward a)
local notation "D" => Functor.obj (Scheme.Modules.pushforward b)

include hO hP ho hp hf ht hy da db pv in
/-- The two closed curves determine the restriction terms and their
vanishing tests. The remaining high-twist vanishing is on the surface. -/
theorem nativeClosedCurveSurfaceTwists (X Y Z : SurfacePointCut q)
    (e : A 0 0 ≅ SheafOfModules.unit U.ringCatSheaf)
    (frames : ∀ i j, ∃ (ι : Type) (W : ι → V.Opens),
      (∀ r, Nonempty ((B i j).over (W r) ≅ SheafOfModules.unit (V.ringCatSheaf.over (W r)))) ∧
        iSup W = ⊤)
    (qc : ∀ i j, (B i j).IsQuasicoherent)
    (hS : ∀ i j, SurfaceFinite q (S i j))
    (hΩ₀ : Module.Finite K
      (actualNativeAffineModuleCohomology q (D (actualCanonicalModuleAtlasLine C)) 0))
    (hΩ₁ : Module.Finite K
      (actualNativeAffineModuleCohomology q (D (actualCanonicalModuleAtlasLine C)) 1))
    (hX : ∀ i j, RestrictionSequence (S (i + 1) j) (S i j) (R (A i j)))
    (hY : ∀ i j, RestrictionSequence (S i j) (S i (j + 1)) (D (B i j)))
    (xx : ∀ i j, RestrictionSequence (R (A (i + 1) j)) (R (A i j)) (pointSheaf X))
    (xy : ∀ i j, RestrictionSequence (R (A i j)) (R (A i (j + 1))) (pointSheaf Y))
    (yy : ∀ j, RestrictionSequence (D (B 0 j)) (D (B 0 (j + 1))) (pointSheaf Z))
    (ka : ∀ i j, PointCokernels q (R (A 0 0)) (R (A i j)))
    (kb : ∀ i j, PointCokernels q (D (B i j)) (D (actualCanonicalModuleAtlasLine C)))
    (h₂ : ∀ i j, ∃ k, j ≤ k ∧
      Subsingleton (actualNativeAffineModuleCohomology q (S i k) 2)) :
    Nonempty (ExactSurfaceTwists X Y Z) := by
  classical
  refine nativeExactSurfaceTwists L M O P F G hO hP ho hp hf t ht y hy X Y Z
    (fun i j => R (A i j)) (fun i j => D (B i j)) (D (actualCanonicalModuleAtlasLine C))
    hS ⟨hΩ₀, hΩ₁, closed_curve_nativeH2_zero q b db _⟩ hX hY
    (fun i j => closed_curve_nativeH2_zero q a da (A i j))
    (fun i j => closed_curve_nativeH2_zero q b db (B i j)) xx xy yy ka kb ?_ ?_ h₂
  · intro i j hm
    apply closed_pushforward_nativeH0_zero q a (A i j)
    let E := (Scheme.Modules.pushforward a).mapIso e
    exact ⟨fun f g => (cancel_epi E.hom).mp (hm.elim _ _)⟩
  · intro i j hm
    obtain ⟨ι, W, hW, hw⟩ := frames i j
    let _ := qc i j
    exact closed_pushforward_nativeH1_zero q b pv C (B i j) W
      (fun r => Classical.choice (hW r)) hw hm

end WP.NefFoundations.NativeCuts
