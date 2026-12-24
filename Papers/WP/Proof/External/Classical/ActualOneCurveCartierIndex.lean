import Papers.WP.Proof.External.Classical.ActualMixedSectionDegreeBound
import Papers.WP.Proof.External.Classical.ActualOnePointNefViaOneCurve

/-! Surface index and actual cycle cuts with no point-cokernel or duality input. -/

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
    {U V : Scheme.{0}} [IsIntegral U] [IsNoetherian U]
    [IrreducibleSpace ↥V] [NoetherianSpace ↥V]
    (a : U ⟶ T) [IsClosedImmersion a] (b : V ⟶ T) [IsClosedImmersion b]
    (da : topologicalKrullDim U ≤ 1) (db : topologicalKrullDim V ≤ 1)

local notation "A" => R (cutModule a)
local notation "B" => R (cutModule b)
local notation "D" => columnPower L O F 1
local notation "E" => columnPower M P G 1

omit [IsIntegral T] [T.IsSeparated] in
include hO hP da in
/-- The common origin on the first curve has finite cohomology from
the two adjacent surface terms and the closed support bound. -/
theorem first_curve_finite (ha : lineDual D ≅ ideal a)
    (hS : ∀ i j, SurfaceFinite q (S i j)) : CurveFinite q (cutModule a) := by
  have r := mixedTwist_row L O F M P G hO hP a ha 0 0
  have h := r.curveFinite (hS _ _) (hS _ _)
    ((mixedTwist_killed L M O P F G a 0 0).nativeH2 a q da)
  exact h.transfer (mixedTwist_zero L M O P F G hO hP _)

include hO hP ho hp ht hy da db in
/-- The nonempty-rank case of the actual one-curve construction. The
only effectiveness assertion follows from the power comparison. -/
theorem oneCurveTwistsOfIntegralCut (X Y Z : SurfacePointCut q)
    (ha : lineDual D ≅ ideal a) (hb : lineDual E ≅ ideal b)
    (xx : CartierPoint a D X) (xy : CartierPoint a E Y) (yy : CartierPoint b E Z)
    (hS : ∀ i j, SurfaceFinite q (S i j)) (hx : 0 < X.rank) :
    Nonempty (OneCurveTwists X Y Z) := by
  have hf := first_curve_finite L M O P F G hO hP a da ha hS
  refine nativeOneCurveTwists L M O P F G hO hP ho hp t ht y hy a b da db
    X Y Z ha hb xx xy yy hS ?_
  intro m hn
  exact (not_subsingleton_iff_nontrivial.mpr hn
    (mixed_ray_zero L M O P F G hO hP a da hf xx xy hx m)).elim

include hO hP ho hp ht hy da db in
/-- The original finite cycle degrees use the same scale in the actual
one-curve pencil. No extra positivity of the first degree is required. -/
theorem oneCurveCycleCutOfCartier [IsProper q] (X Y Z : SurfacePointCut q)
    (ha : lineDual D ≅ ideal a) (hb : lineDual E ≅ ideal b)
    (xx : CartierPoint a D X) (xy : CartierPoint a E Y) (yy : CartierPoint b E Z)
    (hS : ∀ i j, SurfaceFinite q (S i j)) {μ : ℕ → ℝ} {k : ℕ} (s : ℝ) (hs : s ≠ 0)
    (h₁ : (actualProperCycleDegree q X.cycle : ℝ) = s * μ (k - 1))
    (h₂ : (actualProperCycleDegree q Y.cycle : ℝ) = s * μ k)
    (h₃ : (actualProperCycleDegree q Z.cycle : ℝ) = s * μ (k + 1)) :
    OneCurveCycleCut K μ k :=
  ⟨T, q, inferInstance, X, Y, Z, s, hs, h₁, h₂, h₃,
    oneCurveTwistsOfIntegralCut L M O P F G hO hP ho hp t ht y hy a b da db
      X Y Z ha hb xx xy yy hS⟩

end WP.NefFoundations.NativeCuts
