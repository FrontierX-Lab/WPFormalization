import Papers.WP.Proof.External.Classical.ActualSurfaceIndexFromExactTwists
import Papers.WP.Proof.External.Classical.ActualRestrictionFiniteCohomology
import Papers.WP.Proof.External.Classical.ActualNegativeTwistNativeH0

/-!
# The surface grid on the original line modules

Work on one integral scheme with the two original line modules. For the
twists Hom(L^i,M^j) only sheaf restriction sequences are needed. The long
sequences, point coefficients, restricted finiteness and negative twisting
vanishing are derived on these same modules.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {T : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of K)}

/-- A nonzero map of curve lines has a point quotient after trivializing
the restriction on its finite support. -/
def PointCokernels (q : T ⟶ Spec (CommRingCat.of K)) (A B : T.Modules) : Prop :=
  ∀ f : A ⟶ B, f ≠ 0 → Mono f ∧ ∃ C : SurfacePointCut q, Nonempty (cokernel f ≅ pointSheaf C)

/-- A nonzero map with a point cokernel supplies the effectiveness term
in the exact grid. -/
theorem PointCokernels.effective {A B : T.Modules} (hk : PointCokernels q A B)
    (ha : CurveFinite q A) (hb : CurveFinite q B) (hn : Nontrivial (A ⟶ B)) :
    ∃ C : SurfacePointCut q, CurveCutExact ha.terms hb.terms C := by
  obtain ⟨f, hf⟩ := exists_ne (0 : A ⟶ B)
  obtain ⟨hm, C, ⟨e⟩⟩ := hk f hf
  exact ⟨C, (restriction_of_mono_iso f e).point ha hb⟩

private abbrev openUnit (U : T.Opens) := SheafOfModules.unit (T.ringCatSheaf.over U)

variable (L M : T.Modules) {ι κ : Type} (O : ι → T.Opens) (P : κ → T.Opens)
    (F : ∀ i, L.over (O i) ≅ openUnit (O i))
    (G : ∀ j, M.over (P j) ≅ openUnit (P j))

/-- Positive powers of the second line in its specified frames. -/
def columnPower (j : ℕ) : T.Modules :=
  actualZariskiGluedLine P (fun a b => actualOpenFrameTransition P G a b ^ j)

/-- The actual sheaf of mixed twists at the indicated grid position. -/
def twistGrid (i j : ℕ) : T.Modules :=
  negativeTwist L (columnPower M P G j) O F i

variable [IsIntegral T] [IsNoetherian T] [T.IsSeparated]
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (ho : ∀ i, IsAffineOpen (O i)) (hp : ∀ j, IsAffineOpen (P j))
    (hf : ∀ j, Module.Finite K
      (((affineGroundModuleSheafFunctor q).obj (columnPower M P G j)).obj.obj (op ⊤)))
    (t : SheafOfModules.unit T.ringCatSheaf ⟶ L) (ht : t ≠ 0)
    (y : Spec (CommRingCat.of K) ⟶ T) (hy : (Scheme.Modules.pullback y).map t = 0)

include hO hP ho hp hf ht hy in
/-- Vanishing is obtained on the entire row beyond a threshold that may
depend on the positive exponent j. -/
theorem twistGrid_low (i j : ℕ) :
    ∃ k : ℕ, i ≤ k ∧
      Subsingleton (actualNativeAffineModuleCohomology q (twistGrid L M O P F G k j) 0) := by
  let _ := hf j
  obtain ⟨m, hm⟩ := negativeTwist_eventually_zero q L (columnPower M P G j) O P F
    (actualFramedLinePower_overFrame M P G j) hO hP ho hp t ht y hy
  exact ⟨max i m, le_max_left _ _, hm _ (le_max_right _ _)⟩

local notation "S" => twistGrid L M O P F G

include hO hP ho hp hf ht hy in
/-- Construct the original grid of exact cohomology sequences from
the geometric sheaf maps. The curve duality required is only that the
absence of maps to Ω kills H¹. The column vanishing input is for H². -/
theorem nativeExactSurfaceTwists (X Y Z : SurfacePointCut q)
    (A B : ℕ → ℕ → T.Modules) (Ω : T.Modules)
    (hS : ∀ i j, SurfaceFinite q (S i j)) (hΩ : CurveFinite q Ω)
    (hX : ∀ i j, RestrictionSequence (S (i + 1) j) (S i j) (A i j))
    (hY : ∀ i j, RestrictionSequence (S i j) (S i (j + 1)) (B i j))
    (a₂ : ∀ i j, Subsingleton (actualNativeAffineModuleCohomology q (A i j) 2))
    (b₂ : ∀ i j, Subsingleton (actualNativeAffineModuleCohomology q (B i j) 2))
    (xx : ∀ i j, RestrictionSequence (A (i + 1) j) (A i j) (pointSheaf X))
    (xy : ∀ i j, RestrictionSequence (A i j) (A i (j + 1)) (pointSheaf Y))
    (yy : ∀ j, RestrictionSequence (B 0 j) (B 0 (j + 1)) (pointSheaf Z))
    (ka : ∀ i j, PointCokernels q (A 0 0) (A i j))
    (kb : ∀ i j, PointCokernels q (B i j) Ω)
    (h₀ : ∀ i j, Subsingleton (A 0 0 ⟶ A i j) →
      Subsingleton (actualNativeAffineModuleCohomology q (A i j) 0))
    (h₁ : ∀ i j, Subsingleton (B i j ⟶ Ω) →
      Subsingleton (actualNativeAffineModuleCohomology q (B i j) 1))
    (h₂ : ∀ i j, ∃ k, j ≤ k ∧
      Subsingleton (actualNativeAffineModuleCohomology q (S i k) 2)) :
    Nonempty (ExactSurfaceTwists X Y Z) := by
  have ha (i j) := (hX i j).curveFinite (hS _ _) (hS _ _) (a₂ i j)
  have hb (i j) := (hY i j).curveFinite (hS _ _) (hS _ _) (b₂ i j)
  refine ⟨⟨fun i j => (hS i j).terms, fun i j => (ha i j).terms,
    fun i j => (hb i j).terms, hΩ.terms,
    fun i j => (hX i j).surface (hS _ _) (hS _ _) (ha i j),
    fun i j => (hY i j).surface (hS _ _) (hS _ _) (hb i j),
    fun i j => (xx i j).point (ha _ _) (ha _ _),
    fun i j => (xy i j).point (ha _ _) (ha _ _),
    fun j => (yy j).point (hb _ _) (hb _ _), ?_, ?_,
    twistGrid_low L M O P F G hO hP ho hp hf t ht y hy, h₂⟩⟩
  · intro i j hn
    apply (ka i j).effective (ha 0 0) (ha i j)
    exact not_subsingleton_iff_nontrivial.mp
      (fun hs => not_subsingleton_iff_nontrivial.mpr hn (h₀ i j hs))
  · intro i j hn
    apply (kb i j).effective (hb i j) hΩ
    exact not_subsingleton_iff_nontrivial.mp
      (fun hs => not_subsingleton_iff_nontrivial.mpr hn (h₁ i j hs))

end WP.NefFoundations.NativeCuts
