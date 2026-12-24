import Papers.WP.Proof.External.Classical.ActualClosedCutTwistVanishing
import Papers.WP.Proof.External.Classical.ActualSurfaceTwistsFromSchemeModules

/-!
# From the original two ideal identifications and three cuts to the exact grid

Positive-axis, negative-axis and mixed restriction sequences are all
derived here. The same two curve ideals force support and the degree-zero
test. The remaining duality test concerns only the second curve.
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

/-- At the origin the actual mixed twist is the original sheaf. -/
def mixedTwist_zero (hO : iSup O = ⊤) (hP : iSup P = ⊤) (A : T.Modules) :
    R A 0 0 ≅ A :=
  unitSourceIso T (columnPower_zero L O F hO) _ ≪≫
    unitSourceIso T (unitSourceIso T (columnPower_zero M P G hP) (unit T)) A

/-- No projection formula is needed to keep mixed twists on the curve. -/
theorem mixedTwist_killed {U : Scheme.{0}} (a : U ⟶ T) (i j : ℕ) :
    KilledByCut a (R (cutModule a) i j) :=
  ((cutModule_killed a).hom a (lineDual (columnPower M P G j))).hom a (columnPower L O F i)

variable [IsIntegral T] [IsNoetherian T] [T.IsSeparated]
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (ho : ∀ i, IsAffineOpen (O i)) (hp : ∀ j, IsAffineOpen (P j))
    (hf : ∀ j, Module.Finite K
      (((affineGroundModuleSheafFunctor q).obj (columnPower M P G j)).obj.obj (op ⊤)))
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

include hO hP ho hp hf ht hy da db in
/-- Only three initial point exact sequences are used for the five families
of restriction sequences in the surface grid. The second curve terms are
taken with positive exponent j+1, including the first quotient at j=0. -/
theorem nativeSurfaceTwistsFromThreeCuts (X Y Z : SurfacePointCut q) (Ω : T.Modules)
    (ha : lineDual D ≅ ideal a) (hb : lineDual E ≅ ideal b)
    (xx : RestrictionSequence (homSheaf T D (cutModule a)) (cutModule a) (pointSheaf X))
    (xy : RestrictionSequence (homSheaf T E (cutModule a)) (cutModule a) (pointSheaf Y))
    (yy : RestrictionSequence (homSheaf T E (cutModule b)) (cutModule b) (pointSheaf Z))
    (hS : ∀ i j, SurfaceFinite q (S i j)) (hΩ : CurveFinite q Ω)
    (ka : ∀ i j, PointCokernels q (A 0 0) (A i j))
    (kb : ∀ i j, PointCokernels q (B i (j + 1)) Ω)
    (h₁ : ∀ i j, Subsingleton (B i (j + 1) ⟶ Ω) →
      Subsingleton (actualNativeAffineModuleCohomology q (B i (j + 1)) 1))
    (h₂ : ∀ i j, ∃ k, j ≤ k ∧
      Subsingleton (actualNativeAffineModuleCohomology q (S i k) 2)) :
    Nonempty (ExactSurfaceTwists X Y Z) := by
  refine nativeExactSurfaceTwists L M O P F G hO hP ho hp hf t ht y hy X Y Z A
    (fun i j => B i (j + 1)) Ω hS hΩ
    (mixedTwist_row L O F M P G hO hP a ha)
    (mixedTwist_column L O F M P G hO hP b hb)
    (fun i j => (mixedTwist_killed L M O P F G a i j).nativeH2 a q da)
    (fun i j => (mixedTwist_killed L M O P F G b i (j + 1)).nativeH2 b q db)
    (mixedTwist_negative_point L O F M P G hO hP xx)
    (mixedTwist_positive_point L O F M P G hO hP xy)
    (fun j => mixedTwist_positive_point L O F M P G hO hP yy 0 (j + 1)) ka kb ?_ h₁ h₂
  intro i j hz
  apply (mixedTwist_killed L M O P F G a i j).nativeH0 a q
  let e := mixedTwist_zero L M O P F G hO hP (cutModule a)
  exact ⟨fun f g => (cancel_epi e.hom).mp (hz.elim _ _)⟩

end WP.NefFoundations.NativeCuts
