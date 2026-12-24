import Papers.WP.Proof.External.Classical.ActualLineEmbeddingsFromMixedSections
import Papers.WP.Proof.External.Classical.ActualPointCutCohomologyGrowth

/-!
# From one nonzero mixed section to arbitrarily high powers

An injection L^i|A → M^j|A is twisted and composed on the same curve
to compare L^(ni)|A and M^(nj)|A. No choice of a zero divisor is used.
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

variable {K : Type} [Field K] {X Y : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    (L : X.Modules) {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) (A : X.Modules)

local notation "P" => columnPower L O F

/-- The positive powers acting on a fixed curve module. -/
abbrev positiveTower (i : ℕ) := lineTwist (P i) A

/-- The zero-th twist is intrinsically the original module. -/
def positiveTower_zero (h : iSup O = ⊤) : positiveTower L O F A 0 ≅ A :=
  unitSourceIso X (unitSourceIso X (columnPower_zero L O F h) (unit X)) A

include hO in
/-- The positive tower has the specified point quotient at every step. -/
theorem positiveTower_cut {C : SurfacePointCut q}
    (s : RestrictionSequence (homSheaf X (P 1) A) A (pointSheaf C)) (i : ℕ) :
    RestrictionSequence (positiveTower L O F A i) (positiveTower L O F A (i + 1))
      (pointSheaf C) :=
  (positive_power_point_sequence L O F hO s (i + 1)).transport
    (lineTwist_succ_cancel L O F A i hO).symm (Iso.refl _) (Iso.refl _)

include hO in
/-- Finiteness along the entire positive tower follows from its origin. -/
theorem positiveTower_finite [IrreducibleSpace ↥Y] [NoetherianSpace ↥Y]
    [NoetherianSpace ↥X] (a : Y ⟶ X) [IsClosedImmersion a]
    (da : topologicalKrullDim Y ≤ 1) (hf : CurveFinite q (cutModule a))
    {C : SurfacePointCut q}
    (s : RestrictionSequence (homSheaf X (P 1) (cutModule a)) (cutModule a) (pointSheaf C))
    (i : ℕ) : CurveFinite q (positiveTower L O F (cutModule a) i) := by
  induction i with
  | zero => exact hf.transfer (positiveTower_zero L O F _ hO).symm
  | succ i ih =>
    exact ih.pointStep (positiveTower_cut L O F hO _ s i)
      (((cutModule_killed a).hom a (lineDual (P (i + 1)))).nativeH2 a q da)

variable (M : X.Modules) {κ : Type} (W : κ → X.Opens)
    (G : ∀ i, M.over (W i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (W i)))
    (hW : iSup W = ⊤)

local notation "Q" => columnPower M W G
local notation "U" => positiveTower L O F A
local notation "V" => positiveTower M W G A

include hO hW in
/-- Tensoring an embedding between two powers yields embeddings
between the corresponding common multiples. -/
theorem positiveTower_powers (i j : ℕ) (h : ModuleEmbedding (U i) (V j)) (n : ℕ) :
    ModuleEmbedding (U (n * i)) (V (n * j)) := by
  induction n with
  | zero =>
    rw [zero_mul, zero_mul]
    exact ModuleEmbedding.ofIso
      (positiveTower_zero L O F A hO ≪≫ (positiveTower_zero M W G A hW).symm)
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    have h₁ := h.twist (P (n * i)) O hO (actualFramedLinePower_overFrame L O F (n * i))
    have h₂ := ih.twist (Q j) W hW (actualFramedLinePower_overFrame M W G j)
    refine (ModuleEmbedding.ofIso (lineTwist_add L O F hO A (n * i) i).symm).trans ?_
    refine h₁.trans ((ModuleEmbedding.ofIso
      (internalHomSwapIso (lineDual (P (n * i))) (lineDual (Q j)) A)).trans ?_)
    rw [Nat.add_comm (n * j) j]
    exact h₂.trans (ModuleEmbedding.ofIso (lineTwist_add M W G hW A j (n * j)))

include hO hW in
/-- A single nonzero section supplies the power comparisons on the original
surface via the actual direct image of the integral curve. -/
theorem positiveTower_of_section [IsIntegral Y] [IsNoetherian Y]
    (a : Y ⟶ X) (i j : ℕ)
    (hn : Nontrivial (actualNativeAffineModuleCohomology q
      (mixedTwist L O F M W G (cutModule a) i j) 0)) (n : ℕ) :
    ModuleEmbedding (positiveTower L O F (cutModule a) (n * i))
      (positiveTower M W G (cutModule a) (n * j)) := by
  let f := actualFramedLinePower_overFrame L O F i
  let g := lineDualFrame (Q j) W (actualFramedLinePower_overFrame M W G j)
  have he := embedding_of_double_hom_section a q (P i) (lineDual (Q j)) O W hO hW f g hn
  apply positiveTower_powers L O F hO (cutModule a) M W G hW i j _ n
  exact (he.twist (P i) O hO f).trans (ModuleEmbedding.ofIso (lineTwist_cancel (P i) O hO f _))

end WP.NefFoundations.NativeCuts
