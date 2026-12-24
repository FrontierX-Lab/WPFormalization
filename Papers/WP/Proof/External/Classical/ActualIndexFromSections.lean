import Papers.WP.Proof.External.Classical.ActualTriangularSectionBound
import Papers.WP.Proof.External.Classical.ActualQuadraticSectionLowerBound
import Papers.WP.Proof.External.Classical.ActualLowFiniteAxisVanishing
import Papers.WP.Proof.External.Classical.ActualSectionGrowthTest

/-! The surface index by counting sections, independently of degree-two cohomology. -/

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
    [IsIntegral V] [NoetherianSpace ↥V]
    (a : U ⟶ T) [IsClosedImmersion a] (b : V ⟶ T) [IsClosedImmersion b]
    (da : topologicalKrullDim U ≤ 1) (db : topologicalKrullDim V ≤ 1)

local notation "A" => R (cutModule a)
local notation "B" => R (cutModule b)
local notation "D" => columnPower L O F 1
local notation "E" => columnPower M P G 1


include hO hP ho hp da db in
/-- The calculation on the two curves uses only finite first cohomology
of the untwisted surface and no duality or higher obstruction bounds. -/
theorem index_from_sections [IsProper q] (X Y Z : SurfacePointCut q)
    (ha : lineDual D ≅ ideal a) (hb : lineDual E ≅ ideal b)
    (xx : CartierPoint a D X) (xy : CartierPoint a E Y) (yy : CartierPoint b E Z)
    (one : Module.Finite K (actualNativeAffineModuleCohomology q (unit T) 1))
    (hx : 0 < X.rank) : (X.rank : ℝ) * Z.rank ≤ (Y.rank : ℝ) ^ 2 := by
  let f := actualFramedLinePower_overFrame L O F
  let r := actualFramedLinePower_overFrame M P G
  let row := mixedTwist_row L O F M P G hO hP a ha
  let col := mixedTwist_column L O F M P G hO hP b hb 0
  have hxx := mixedTwist_negative_point L O F M P G hO hP (xx.sequence a D O hO (f 1))
  have hyy := mixedTwist_positive_point L O F M P G hO hP (yy.sequence b E P hP (r 1))
  have bz (j : ℕ) := (mixedTwist_killed L M O P F G b 0 (j + 1)).nativeH2 b q db
  have hf := curveFinite_cut q a da
  have v := (curveFinite_cut q b db).transfer (mixedTwist_zero L M O P F G hO hP _).symm
  have s : LowFinite q (unit T) := by
    let _ := unitSections_finite q
    exact ⟨Module.Finite.equiv (nativeSections q (unit T)).symm, one⟩
  let e : S 0 0 ≅ unit T := unitSourceIso T (columnPower_zero L O F hO) _ ≪≫
    columnPower_zero M P G hP
  have hs := s.transfer e.symm
  apply index_of_section_growth (u := lowEuler q (S 0 0)) (v := lowEuler q (B 0 0))
    (Nat.cast_pos.mpr hx)
  intro m
  obtain ⟨fin, lower⟩ := positive_sections_lower (S 0) (B 0) col (hyy 0) hs v bz (X.rank * m)
  have hz := mixed_ray_zero L M O P F G hO hP a da hf xx xy hx m
  have hw := grid_vanish_of_low L M O P F G hO hP ho hp a ha (Y.rank * m + 1) _ fin
  have upper := triangular_section_bound (fun i => S i (X.rank * m))
    (fun i => A i (X.rank * m)) (fun i => row i _) (fun i => hxx i _) _ hz hw
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using lower.trans upper

end WP.NefFoundations.NativeCuts
