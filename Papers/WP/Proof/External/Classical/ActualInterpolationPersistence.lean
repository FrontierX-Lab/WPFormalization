import Papers.WP.Proof.External.Classical.ActualSectionMapFunctoriality
import Papers.WP.Proof.External.Classical.ActualInterpolatingRankGrowth

/-! Propagation of a single interpolation test and section rank growth. -/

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


variable {K : Type} [Field K] {T : Scheme.{0}} (q : T ⟶ Spec (CommRingCat.of K))
    (L : T.Modules) {A B C : T.Modules}

local notation "N" => lineStep L
local notation "P" => powerStep L

/-- Restriction on the actual global sections of the iterated twists. -/
abbrev towerMap (r : A ⟶ B) (j : ℕ) :=
  nativeMap q ((P j).map r) 0

private theorem tower_square (r : A ⟶ B) (f : A ⟶ (N).obj A) (g : B ⟶ (N).obj B)
    (w : r ≫ g = f ≫ (N).map r) (j : ℕ) (x : globalSpace q ((P j).obj A)) :
    towerMap q L g j (towerMap q L r j x) = towerMap q L r (j + 1) (towerMap q L f j x) := by
  change nativeMap q ((P j).map g) 0 (nativeMap q ((P j).map r) 0 x) =
    nativeMap q ((P j).map ((N).map r)) 0 (nativeMap q ((P j).map f) 0 x)
  rw [← global_comp, ← global_comp, ← Functor.map_comp, ← Functor.map_comp, w]

/-- A section trivializing the line on the finite cut propagates the single
surjective evaluation to all higher twists. -/
theorem interpolation_stable (r : A ⟶ B) (f : A ⟶ (N).obj A) (e : B ≅ (N).obj B)
    (w : r ≫ e.hom = f ≫ (N).map r) (n : ℕ) (h : Function.Surjective (towerMap q L r n))
    (j : ℕ) (hj : n ≤ j) : Function.Surjective (towerMap q L r j) := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    intro y
    obtain ⟨z, hz⟩ := (globalIso q ((P j).mapIso e)).surjective y
    obtain ⟨x, rfl⟩ := ih z
    exact ⟨towerMap q L f j x, (tower_square q L r f e.hom w j x).symm.trans hz⟩

variable {ι : Type} (O : ι → T.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))

include F hO in
/-- A second section cuts out the finite scheme on the curve. Multiplying
the old restriction image by it produces independent sections in the new
image vanishing at the entire finite scheme. -/
theorem interpolation_rank_step (r : A ⟶ B) (p : B ⟶ C)
    (f : A ⟶ (N).obj A) (g : B ⟶ (N).obj B) [Mono g]
    (w : r ≫ g = f ≫ (N).map r) (hw : g ≫ (N).map p = 0)
    (j : ℕ) (h : Function.Surjective (towerMap q L (r ≫ p) (j + 1)))
    (hb : Module.Finite K (globalSpace q ((P (j + 1)).obj B))) :
    Module.finrank K (towerMap q L r j).range +
      Module.finrank K (globalSpace q ((P (j + 1)).obj C)) ≤
      Module.finrank K (towerMap q L r (j + 1)).range := by
  let _ := powerStep_mono L O hO F g j
  refine restriction_rank_growth (towerMap q L r j) (towerMap q L r (j + 1))
    (towerMap q L f j) (towerMap q L g j) (towerMap q L p (j + 1))
    (tower_square q L r f g w j) (global_injective q _) ?_ ?_ inferInstance
  · intro x
    change nativeMap q ((P j).map ((N).map p)) 0 (nativeMap q ((P j).map g) 0 x) = 0
    rw [← global_comp, ← Functor.map_comp, hw, Functor.map_zero, global_zero]
  · intro y
    obtain ⟨x, hx⟩ := h y
    refine ⟨x, ?_⟩
    unfold towerMap at hx
    rw [Functor.map_comp, global_comp] at hx
    exact hx

end WP.NefFoundations.NativeCuts
