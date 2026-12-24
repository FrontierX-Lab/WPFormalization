import Papers.WP.Proof.External.Classical.ActualMixedCartierOrigins

/-!
# The exact surface grid from three Cartesian squares

The points are specified by Cartier equations and scheme-theoretic
pullbacks. All restriction exactness, the two curve support bounds,
the degree-zero criterion and the canonical duality test are proved
from those objects and the given prestable second curve.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

open WP.Geometry.Prestable

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {T : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of K)}
    (L M : T.Modules) {ι κ : Type} (O : ι → T.Opens) (P : κ → T.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (T.ringCatSheaf.over (P j)))

local notation "S" => twistGrid L M O P F G
local notation "R" => mixedTwist L O F M P G

variable [IsAlgClosed K] [CharZero K] [IsIntegral T] [IsNoetherian T] [T.IsSeparated]
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (ho : ∀ i, IsAffineOpen (O i)) (hp : ∀ j, IsAffineOpen (P j))
    (t : unit T ⟶ L) (ht : t ≠ 0)
    (y : Spec (CommRingCat.of K) ⟶ T) (hy : (Scheme.Modules.pullback y).map t = 0)
    {U V : Scheme.{0}} [IrreducibleSpace ↥U] [NoetherianSpace ↥U]
    [IrreducibleSpace ↥V] [NoetherianSpace ↥V]
    [IsReduced V] [V.IsSeparated]
    (a : U ⟶ T) [IsClosedImmersion a] (b : V ⟶ T) [IsClosedImmersion b]
    (da : topologicalKrullDim U ≤ 1) (db : topologicalKrullDim V ≤ 1)

local notation "A" => R (cutModule a)
local notation "B" => R (cutModule b)
local notation "D" => columnPower L O F 1
local notation "E" => columnPower M P G 1

variable {g : ℕ} (p : PrestableFieldFibre (b ≫ q) g)
    (C : ∀ y : V, ActualRelativeCanonicalModuleFrame (b ≫ q) y)

local notation "Ω" => Functor.obj (Scheme.Modules.pushforward b) (actualCanonicalModuleAtlasLine C)

include hO hP ho hp ht hy da db p in
/-- This construction does not assume any family of short exact sequences,
any curve comparison map, or a cohomological duality implication. -/
theorem nativeSurfaceTwistsFromCartierSquares (X Y Z : SurfacePointCut q)
    (ha : lineDual D ≅ ideal a) (hb : lineDual E ≅ ideal b)
    (xx : CartierPoint a D X) (xy : CartierPoint a E Y) (yy : CartierPoint b E Z)
    (hS : ∀ i j, SurfaceFinite q (S i j))
    (hΩ₀ : Module.Finite K (actualNativeAffineModuleCohomology q Ω 0))
    (hΩ₁ : Module.Finite K (actualNativeAffineModuleCohomology q Ω 1))
    (ka : ∀ i j, PointCokernels q (A 0 0) (A i j))
    (kb : ∀ i j, PointCokernels q (B i (j + 1)) Ω)
    (h₂ : ∀ i j, ∃ k, j ≤ k ∧
      Subsingleton (actualNativeAffineModuleCohomology q (S i k) 2)) :
    Nonempty (ExactSurfaceTwists X Y Z) := by
  let f := actualFramedLinePower_overFrame L O F
  let r := actualFramedLinePower_overFrame M P G
  refine nativeSurfaceTwistsFromThreeCuts L M O P F G hO hP ho hp
    (fun j => twistGrid_axis_finite L M O P F G hO j (hS 0 j)) t ht y hy a b da db
    X Y Z Ω ha hb (xx.sequence a D O hO (f 1)) (xy.sequence a E P hP (r 1))
    (yy.sequence b E P hP (r 1)) hS ⟨hΩ₀, hΩ₁, closed_curve_nativeH2_zero q b db _⟩
    ka kb ?_ h₂
  intro i j hz
  exact doubleHomCut_nativeH1 b (columnPower L O F i) (lineDual (columnPower M P G (j + 1)))
    O P hO hP (f i) (lineDualFrame _ P (r (j + 1))) q p C hz

end WP.NefFoundations.NativeCuts
