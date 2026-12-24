import Papers.WP.Proof.External.Classical.ActualMixedCartierOrigins
import Papers.WP.Proof.External.Classical.ActualSurfaceIndexViaOneCurve

/-!
# Native Cartier proof using only the first curve for the interior

No surface high-twist vanishing or canonical data are needed.
Only sections on one shifted ray on the first curve are tested.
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
    (t : unit T ⟶ L) (ht : t ≠ 0)
    (y : Spec (CommRingCat.of K) ⟶ T) (hy : (Scheme.Modules.pullback y).map t = 0)
    {U V : Scheme.{0}} [IrreducibleSpace ↥U] [NoetherianSpace ↥U]
    [IrreducibleSpace ↥V] [NoetherianSpace ↥V]
    (a : U ⟶ T) [IsClosedImmersion a] (b : V ⟶ T) [IsClosedImmersion b]
    (da : topologicalKrullDim U ≤ 1) (db : topologicalKrullDim V ≤ 1)

local notation "A" => R (cutModule a)
local notation "B" => R (cutModule b)
local notation "D" => columnPower L O F 1
local notation "E" => columnPower M P G 1

include hO hP ho hp ht hy da db in
/-- All surface restrictions and curve cuts are built from original Cartier
squares. Only the positive axis of the second curve enters the construction. -/
theorem nativeOneCurveTwists (X Y Z : SurfacePointCut q)
    (ha : lineDual D ≅ ideal a) (hb : lineDual E ≅ ideal b)
    (xx : CartierPoint a D X) (xy : CartierPoint a E Y) (yy : CartierPoint b E Z)
    (hS : ∀ i j, SurfaceFinite q (S i j))
    (he : ∀ m, Nontrivial (actualNativeAffineModuleCohomology q
      (A (Y.rank * m + 1) (X.rank * m)) 0) →
      ∃ C : SurfacePointCut q,
        RestrictionSequence (A 0 0) (A (Y.rank * m + 1) (X.rank * m)) (pointSheaf C)) :
    Nonempty (OneCurveTwists X Y Z) := by
  let f := actualFramedLinePower_overFrame L O F
  let r := actualFramedLinePower_overFrame M P G
  let row := mixedTwist_row L O F M P G hO hP a ha
  let col := mixedTwist_column L O F M P G hO hP b hb 0
  have hA (i j : ℕ) : CurveFinite q (A i j) :=
    (row i j).curveFinite (hS _ _) (hS _ _) ((mixedTwist_killed L M O P F G a i j).nativeH2 a q da)
  have hB (j : ℕ) : CurveFinite q (B 0 (j + 1)) :=
    (col j).curveFinite (hS _ _) (hS _ _)
      ((mixedTwist_killed L M O P F G b 0 (j + 1)).nativeH2 b q db)
  have hxx := mixedTwist_negative_point L O F M P G hO hP (xx.sequence a D O hO (f 1))
  have hxy := mixedTwist_positive_point L O F M P G hO hP (xy.sequence a E P hP (r 1))
  have hyy := mixedTwist_positive_point L O F M P G hO hP (yy.sequence b E P hP (r 1))
  refine ⟨⟨fun i j => (hS i j).terms, fun i j => (hA i j).terms, fun j => (hB j).terms,
    fun i j => (row i j).surface (hS _ _) (hS _ _) (hA i j),
    fun j => (col j).surface (hS _ _) (hS _ _) (hB j),
    fun i j => (hxx i j).point (hA _ _) (hA _ _),
    fun i j => (hxy i j).point (hA _ _) (hA _ _),
    fun j => (hyy 0 (j + 1)).point (hB _) (hB _), ?_, ?_⟩⟩
  · intro m hm
    obtain ⟨C, h⟩ := he m hm
    exact ⟨C, h.point (hA _ _) (hA _ _)⟩
  · intro m
    exact twistGrid_low L M O P F G hO hP ho hp
      (fun j => twistGrid_axis_finite L M O P F G hO j (hS 0 j)) t ht y hy _ _

end WP.NefFoundations.NativeCuts
