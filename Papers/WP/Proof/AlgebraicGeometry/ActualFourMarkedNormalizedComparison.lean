import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedNormalizedParameter
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! Compare the normalized projective line to the existing smooth trivialization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.SmoothBaseP1

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis
local notation "R₀" => BaseRing ℂ
local notation "ρ₀" => parameterMap ℂ
local notation "U₀" => Spec (CommRingCat.of R₀)
local notation "g₀" => RelativeP1.basePoint ℂ R₀ ρ₀
local notation "a₀" => Spec.map (CommRingCat.ofHom ρ₀)

variable {T : Scheme.{0}}
private theorem parameter_projection :
    standardMarks ℂ 2 ≫ pullback.fst axis g₀ = a₀ ≫ linePolynomialChart ℂ false := by
  change (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (parameter ℂ))) ≫
    RelativeP1.polynomialChart ℂ R₀ ρ₀ false) ≫ RelativeP1.toLine ℂ R₀ ρ₀ = _
  rw [Category.assoc, RelativeP1.polynomialChart_original, ← Category.assoc, ← Spec.map_comp]
  apply congrArg (fun z => Spec.map z ≫ linePolynomialChart ℂ false)
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro x
    change Polynomial.eval (parameter ℂ) (Polynomial.map
      (RelativeP1.coefficientMap ℂ R₀ ρ₀) (Polynomial.C x)) = _
    rw [Polynomial.map_C, Polynomial.eval_C]
    rfl
  change Polynomial.eval (parameter ℂ) (Polynomial.map
    (RelativeP1.coefficientMap ℂ R₀ ρ₀) Polynomial.X) = _
  rw [Polynomial.map_X, Polynomial.eval_X]
  rfl

private theorem smooth_mark_projection (u : T ⟶ U₀) (i : Fin 4) :
    baseChangedStandardMark ℂ u i ≫ pullback.fst axis (u ≫ g₀) =
      u ≫ standardMarks ℂ i ≫ pullback.fst axis g₀ := by
  unfold baseChangedStandardMark lineBaseChangeIso
  rw [Category.assoc, iteratedPullbackIso_fst, ← Category.assoc,
    ← Category.assoc u]
  exact congrArg (fun z => z ≫ pullback.fst axis g₀) (pullback.lift_fst _ _ _)

private theorem smooth_mark_base (u : T ⟶ U₀) (i : Fin 4) :
    baseChangedStandardMark ℂ u i ≫ pullback.snd axis (u ≫ g₀) = 𝟙 _ := by
  unfold baseChangedStandardMark lineBaseChangeIso
  rw [Category.assoc, iteratedPullbackIso_snd]
  exact pullback.lift_snd _ _ _

private theorem fixed_projection (u : T ⟶ U₀) (i : Fin 3) :
    baseChangedStandardMark ℂ u (trinionLabels i) ≫ pullback.fst axis (u ≫ g₀) =
      (u ≫ g₀) ≫ specialPoint ℂ i := by
  have h : standardMarks ℂ (trinionLabels i) = RelativeP1.originalRelativeMark ℂ g₀ i := by
    rw [RelativeP1.originalRelativeMark_charts]
    fin_cases i <;> rfl
  rw [smooth_mark_projection, h, RelativeP1.originalRelativeMark_fst, Category.assoc]

variable (F : StableMarkedCurveFamily T 0 4)
local notation "r" => F.prestable.projection
local notation "σ" => F.prestable.marks

/-- The classified point carries the original ordered four sections to the
relative projective line sections of the smooth conic trivialization. -/
def normalized_iso (π : Equiv.Perm (Fin 4)) (u : T ⟶ U₀)
    (a : F.prestable.curve ⟶ projectiveLine ℂ) (ha : IsPullback a r axis (u ≫ g₀))
    (hm : ∀ i, σ (π.symm (trinionLabels i)) ≫ a = (u ≫ g₀) ≫ specialPoint ℂ i)
    (hx : σ (π.symm 2) ≫ a = u ≫ commonToLine ℂ) :
    MarkedFamilyIso r (pullback.snd axis (u ≫ g₀)) σ
      (fun i => baseChangedStandardMark ℂ u (π i)) := by
  refine ⟨ha.isoPullback, ha.isoPullback_hom_snd, ?_⟩
  intro i
  apply pullback.hom_ext
  · rw [Category.assoc, ha.isoPullback_hom_fst]
    have h : π i = 2 ∨ ∃ k, π i = trinionLabels k :=
      (show ∀ j : Fin 4, j = 2 ∨ ∃ k, j = trinionLabels k by decide) (π i)
    rcases h with h | ⟨k, h⟩
    · rw [h, smooth_mark_projection, parameter_projection]
      rw [← h, π.symm_apply_apply] at hx
      exact hx
    specialize hm k
    rw [← h, π.symm_apply_apply] at hm
    rw [h, fixed_projection, hm]
  rw [Category.assoc, ha.isoPullback_hom_snd, F.prestable.section_eq]
  exact (smooth_mark_base _ _).symm

end WP.AlgebraicGeometry.MarkedCurves.FourChart
