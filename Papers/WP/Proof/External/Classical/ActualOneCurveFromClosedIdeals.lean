import Papers.WP.Proof.External.Classical.ActualSurfaceIdealTwistVanishing
import Papers.WP.Proof.External.Classical.ActualRestrictionFinitePropagation
import Papers.WP.Proof.External.Classical.ActualOneCurveCartierIndex

/-!
# A surface grid from closed ideals with only three finite terms

The first curve is integral. Its ideal gives eventual negative vanishing
and its point cuts give section bounds on the shifted ray. The second
curve contributes only its axis and support dimension.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {T : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of K)}
    (L M : T.Modules) {ι κ : Type} (O : ι → T.Opens) (P : κ → T.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (T.ringCatSheaf.over (P j)))

local notation "S" => twistGrid L M O P F G
local notation "R" => mixedTwist L O F M P G

variable [IsIntegral T] [IsNoetherian T] [T.IsSeparated]
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (ho : ∀ i, IsAffineOpen (O i)) (hp : ∀ j, IsAffineOpen (P j))
    {U V : Scheme.{0}} [IsIntegral U] [IsNoetherian U]
    [IrreducibleSpace ↥V] [NoetherianSpace ↥V]
    (a : U ⟶ T) [IsClosedImmersion a] (b : V ⟶ T) [IsClosedImmersion b]
    (da : topologicalKrullDim U ≤ 1) (db : topologicalKrullDim V ≤ 1)

local notation "A" => R (cutModule a)
local notation "B" => R (cutModule b)
local notation "D" => columnPower L O F 1
local notation "E" => columnPower M P G 1

include hO hP ho hp da db in
/-- No rational point, initial section, duality, positivity or cohomology
growth witness is needed in the positive-rank case. -/
theorem idealOneCurveTwists (X Y Z : SurfacePointCut q)
    (ha : lineDual D ≅ ideal a) (hb : lineDual E ≅ ideal b)
    (xx : CartierPoint a D X) (xy : CartierPoint a E Y) (yy : CartierPoint b E Z)
    (s₀ : SurfaceFinite q (S 0 0)) (s₁ : SurfaceFinite q (S 1 0))
    (s₂ : SurfaceFinite q (S 0 1)) (hx : 0 < X.rank) :
    Nonempty (OneCurveTwists X Y Z) := by
  let f := actualFramedLinePower_overFrame L O F
  let r := actualFramedLinePower_overFrame M P G
  let row := mixedTwist_row L O F M P G hO hP a ha
  let col := mixedTwist_column L O F M P G hO hP b hb 0
  have hxx := mixedTwist_negative_point L O F M P G hO hP (xx.sequence a D O hO (f 1))
  have hxy := mixedTwist_positive_point L O F M P G hO hP (xy.sequence a E P hP (r 1))
  have hyy := mixedTwist_positive_point L O F M P G hO hP (yy.sequence b E P hP (r 1))
  have az (i j : ℕ) := (mixedTwist_killed L M O P F G a i j).nativeH2 a q da
  have bz (j : ℕ) := (mixedTwist_killed L M O P F G b 0 (j + 1)).nativeH2 b q db
  have hS := surface_grid_finite S A (fun j => B 0 (j + 1)) row col hxx hxy
    (fun j => hyy 0 (j + 1)) az bz s₀ s₁ s₂
  have hf := first_curve_finite L M O P F G hO hP a da ha hS
  have hA (i j : ℕ) := (row i j).curveFinite (hS _ _) (hS _ _) (az i j)
  have hB (j : ℕ) := (col j).curveFinite (hS _ _) (hS _ _) (bz j)
  refine ⟨⟨fun i j => (hS i j).terms, fun i j => (hA i j).terms, fun j => (hB j).terms,
    fun i j => (row i j).surface (hS _ _) (hS _ _) (hA i j),
    fun j => (col j).surface (hS _ _) (hS _ _) (hB j),
    fun i j => (hxx i j).point (hA _ _) (hA _ _),
    fun i j => (hxy i j).point (hA _ _) (hA _ _),
    fun j => (hyy 0 (j + 1)).point (hB _) (hB _), ?_, ?_⟩⟩
  · intro m hm
    exact (not_subsingleton_iff_nontrivial.mpr hm
      (mixed_ray_zero L M O P F G hO hP a da hf xx xy hx m)).elim
  · intro m
    exact grid_low_of_ideal L M O P F G hO hP ho hp a ha hS _ _

end WP.NefFoundations.NativeCuts
