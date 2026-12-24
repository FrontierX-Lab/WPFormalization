import Papers.WP.Proof.External.Classical.ActualMixedSectionPowerEmbedding

/-!
# A nonzero mixed section has nonnegative degree

This argument uses only the two given point cuts. Repeated embeddings
of the original powers compare two linear functions of the common
multiplier. Their leading coefficients give the desired degree inequality.
-/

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

private theorem leading_coefficients {u v a b : ℝ}
    (h : ∀ n : ℕ, u + n * a ≤ v + n * b) : a ≤ b := by
  by_contra! hba
  obtain ⟨n, hn⟩ := exists_nat_gt ((v - u) / (a - b))
  have ht := (div_lt_iff₀ (sub_pos.mpr hba)).mp hn
  linarith only [ht, h n]

variable {K : Type} [Field K] {T U : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of K)}
    (L M : T.Modules) {ι κ : Type} (O : ι → T.Opens) (P : κ → T.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (T.ringCatSheaf.over (P j)))
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    [IsIntegral U] [IsNoetherian U] [NoetherianSpace ↥T]
    (a : U ⟶ T) [IsClosedImmersion a] (da : topologicalKrullDim U ≤ 1)
    (hf : CurveFinite q (cutModule a)) {X Y : SurfacePointCut q}

local notation "D" => columnPower L O F 1
local notation "E" => columnPower M P G 1
local notation "A" => mixedTwist L O F M P G (cutModule a)

include hO hP da hf in
/-- A section of L^(-i) M^j on the first curve forces i·deg L ≤ j·deg M.
There is no hypothesis about the cokernel of this section. -/
theorem mixed_section_degree (xx : CartierPoint a D X) (xy : CartierPoint a E Y)
    (i j : ℕ) (hn : Nontrivial (actualNativeAffineModuleCohomology q (A i j) 0)) :
    (i : ℝ) * X.rank ≤ (j : ℝ) * Y.rank := by
  let R := positiveTower L O F (cutModule a)
  let S := positiveTower M P G (cutModule a)
  have x := xx.sequence a D O hO (actualFramedLinePower_overFrame L O F 1)
  have y := xy.sequence a E P hP (actualFramedLinePower_overFrame M P G 1)
  have hR := positiveTower_finite L O F hO a da hf x
  have hS := positiveTower_finite M P G hP a da hf y
  have r := curve_sections_growth R (positiveTower_cut L O F hO _ x) hR
  have s := curve_sections_growth S (positiveTower_cut M P G hP _ y) hS
  apply leading_coefficients (u := (hR 0).terms.euler)
    (v := Module.finrank K (actualNativeAffineModuleCohomology q (S 0) 0))
  intro n
  have he := positiveTower_of_section L O F hO M P G hP a i j hn n
  have hr := (r (n * i)).1
  have hs := (s (n * j)).2
  rw [Nat.cast_mul, mul_assoc] at hr hs
  exact hr.trans ((Nat.cast_le.mpr (he.rank (hS (n * j)))).trans hs)

include hO hP da hf in
/-- In particular, every member of the shifted orthogonal ray has zero
sections on the first curve. -/
theorem mixed_ray_zero (xx : CartierPoint a D X) (xy : CartierPoint a E Y)
    (ha : 0 < X.rank) (m : ℕ) :
    Subsingleton (actualNativeAffineModuleCohomology q (A (Y.rank * m + 1) (X.rank * m)) 0) := by
  by_contra! hn
  have h := mixed_section_degree L M O P F G hO hP a da hf xx xy _ _ hn
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul] at h
  linarith only [h, (Nat.cast_pos.mpr ha : (0 : ℝ) < X.rank)]

end WP.NefFoundations.NativeCuts
