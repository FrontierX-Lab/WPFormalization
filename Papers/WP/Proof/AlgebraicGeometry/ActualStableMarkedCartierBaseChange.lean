import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangent
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Arbitrary base change of the actual stable marking and its defining ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n) (f : T ⟶ S) (k : Fin n)

/-- The original marked section is a Cartesian closed immersion on the
literal pullback stable family along an arbitrary original base map. -/
theorem actualStableMarkedSection_baseChange_isPullback :
    IsPullback ((cartesianStableFamily F f).prestable.marks k) f
      (pullback.fst F.prestable.projection f) (F.prestable.marks k) := by
  let p := F.prestable.projection
  let l := pullback.fst p f
  let q := pullback.snd p f
  let σ := F.prestable.marks k
  let τ := (cartesianStableFamily F f).prestable.marks k
  have hτ : τ ≫ l = f ≫ σ := cartesianMarks_fst p f F.prestable.marks F.prestable.section_eq k
  have htq : τ ≫ q = 𝟙 T := (cartesianStableFamily F f).prestable.section_eq k
  have hσ : σ ≫ p = 𝟙 S := F.prestable.section_eq k
  refine IsPullback.of_isLimit' ⟨hτ⟩ (PullbackCone.IsLimit.mk _ (fun c => c.fst ≫ q) ?_ ?_ ?_)
  · intro c
    have hc : c.fst ≫ q ≫ f = c.snd := by
      rw [← pullback.condition, ← Category.assoc, c.condition, Category.assoc, hσ, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, hτ, ← Category.assoc, Category.assoc c.fst q f, hc]
      exact c.condition.symm
    · rw [Category.assoc, htq, Category.comp_id]
  · intro c
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, c.condition, Category.assoc, hσ, Category.comp_id]
  · intro c u hu _
    rw [← hu, Category.assoc, htq, Category.comp_id]

/-- The original scheme-theoretic marking kernel is preserved on the actual
Cartesian pullback, without any flatness assumption on the base map. -/
theorem actualStableMarkedIdeal_baseChange :
    ((cartesianStableFamily F f).prestable.marks k).ker =
      (F.prestable.marks k).ker.comap (pullback.fst F.prestable.projection f) := by
  let : IsClosedImmersion (F.prestable.marks k) := stableMarked_section_isClosedImmersion F k
  let H := actualStableMarkedSection_baseChange_isPullback F f k
  change ((cartesianStableFamily F f).prestable.marks k).ker = _
  rw [← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

end WP.AlgebraicGeometry.MarkedCurves
