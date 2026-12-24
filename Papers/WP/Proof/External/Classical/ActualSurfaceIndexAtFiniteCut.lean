import Papers.WP.Proof.External.Classical.ActualAxisFromDegreeZero
import Papers.WP.Proof.External.Classical.ActualCartierInterpolationLower

/-! Surface index from a single finite scheme interpolation test. -/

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
    [IsIntegral V]
    (a : U ⟶ T) [IsClosedImmersion a] (b : V ⟶ T) [IsClosedImmersion b]
    (da : topologicalKrullDim U ≤ 1) (db : topologicalKrullDim V ≤ 1)

local notation "A" => R (cutModule a)
local notation "D" => columnPower L O F 1
local notation "E" => columnPower M P G 1


include hO hP ho hp da db in
/-- Only geometric cuts and evaluation on a finite scheme are used here.
No surface sheaf cohomology finiteness needs to be provided. -/
theorem index_from_interpolation [IsProper q] (X Y Z : SurfacePointCut q)
    (ha : lineDual D ≅ ideal a) (hb : lineDual E ≅ ideal b)
    (xx : CartierPoint a D X) (xy : CartierPoint a E Y) (yy : CartierPoint b E Z)
    (test : Interpolates q E (WP.Geometry.SectionConormal.evaluation Z.i))
    (hx : 0 < X.rank) : (X.rank : ℝ) * Z.rank ≤ (Y.rank : ℝ) ^ 2 := by
  let f := actualFramedLinePower_overFrame L O F
  let row := mixedTwist_row L O F M P G hO hP a ha
  have hxx := mixedTwist_negative_point L O F M P G hO hP (xx.sequence a D O hO (f 1))
  have hf := curveFinite_cut q a da
  obtain ⟨v, hv⟩ := cartier_lower b M P hP G db hb Z yy test
  apply index_of_section_growth (u := 0) (v := v) (Nat.cast_pos.mpr hx)
  intro m
  obtain ⟨fin, lower⟩ := hv (X.rank * m)
  have hz := mixed_ray_zero L M O P F G hO hP a da hf xx xy hx m
  have hw := grid_vanish_of_sections L M O P F G hO hP ho hp a ha (Y.rank * m + 1) _ fin
  have upper := triangular_section_bound (fun i => S i (X.rank * m))
    (fun i => A i (X.rank * m)) (fun i => row i _) (fun i => hxx i _) _ hz hw
  let e : S 0 (X.rank * m) ≅ columnPower M P G (X.rank * m) :=
    unitSourceIso T (columnPower_zero L O F hO) _
  rw [← (globalIso q e).finrank_eq] at lower
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, mul_zero, zero_add] using lower.trans upper

end WP.NefFoundations.NativeCuts
