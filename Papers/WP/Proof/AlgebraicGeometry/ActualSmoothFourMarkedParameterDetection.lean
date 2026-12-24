import Papers.WP.Proof.AlgebraicGeometry.ActualStableFourMarkedAffineCover
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! The fourth mark detects the original smooth parameter over arbitrary schemes. -/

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

theorem smooth_ground : toMarkedBase ℂ ≫ base = g₀ := by
  change toMarkedBase ℂ ≫ (ProjectiveMarkedSmoothing.baseEmbedding ℂ ≫
    linePolynomialChart ℂ false) ≫ axis = _
  rw [Category.assoc, linePolynomialChart_ground, ← Category.assoc,
    toMarkedBase_original, ← Spec.map_comp]
  rfl

private theorem parameter_line :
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

private theorem mark_projection (u : T ⟶ U₀) (i : Fin 4) :
    baseChangedStandardMark ℂ u i ≫ pullback.fst axis (u ≫ g₀) =
      u ≫ standardMarks ℂ i ≫ pullback.fst axis g₀ := by
  unfold baseChangedStandardMark lineBaseChangeIso
  rw [Category.assoc, iteratedPullbackIso_fst, ← Category.assoc,
    ← Category.assoc u]
  exact congrArg (fun z => z ≫ pullback.fst axis g₀) (pullback.lift_fst _ _ _)

private theorem mark_base (u : T ⟶ U₀) (i : Fin 4) :
    baseChangedStandardMark ℂ u i ≫ pullback.snd axis (u ≫ g₀) = 𝟙 _ := by
  unfold baseChangedStandardMark lineBaseChangeIso
  rw [Category.assoc, iteratedPullbackIso_snd]
  exact pullback.lift_snd _ _ _

private def fixedLabels : Fin 3 → Fin 4 := ![1, 3, 0]

private theorem fixed_marks (u : T ⟶ U₀) (i : Fin 3) :
    baseChangedStandardMark ℂ u (fixedLabels i) = RelativeP1.originalRelativeMark ℂ (u ≫ g₀) i := by
  have h : standardMarks ℂ (fixedLabels i) = RelativeP1.originalRelativeMark ℂ g₀ i := by
    rw [RelativeP1.originalRelativeMark_charts]
    fin_cases i <;> rfl
  apply pullback.hom_ext
  · rw [mark_projection, h, RelativeP1.originalRelativeMark_fst,
      RelativeP1.originalRelativeMark_fst, Category.assoc]
  exact (mark_base u _).trans (RelativeP1.originalRelativeMark_ground ℂ _ i).symm

private theorem rigid_over_line (y z : T ⟶ Spec (CommRingCat.of ℂ)) (h : y = z)
    (e : pullback axis y ≅ pullback axis z)
    (he : e.hom ≫ pullback.snd axis z = pullback.snd axis y)
    (hm : ∀ i, RelativeP1.originalRelativeMark ℂ y i ≫ e.hom =
      RelativeP1.originalRelativeMark ℂ z i) :
    e.hom ≫ pullback.fst axis z = pullback.fst axis y := by
  subst z
  let a : MarkedFamilyIso (pullback.snd axis y) (pullback.snd axis y)
      (RelativeP1.originalRelativeMark ℂ y) (RelativeP1.originalRelativeMark ℂ y) := ⟨e, he, hm⟩
  have ha : a = MarkedFamilyIso.refl _ _ :=
    (RelativeP1.originalRelativeMark_whole_automorphism_subsingleton ℂ y).elim _ _
  have h' : e = Iso.refl _ := congrArg MarkedFamilyIso.iso ha
  rw [h', Iso.refl_hom, Category.id_comp]

/-- On the smooth affine parameter scheme, a marked isomorphism of the two actual
trivialized families determines the parameter even over a nonreduced test. -/
theorem smooth_parameter_injective (u v : T ⟶ U₀) (h : u ≫ g₀ = v ≫ g₀)
    (e : MarkedFamilyIso (pullback.snd axis (u ≫ g₀)) (pullback.snd axis (v ≫ g₀))
      (baseChangedStandardMark ℂ u) (baseChangedStandardMark ℂ v)) : u = v := by
  have hf := rigid_over_line _ _ h e.iso e.hom_over (by
    intro i
    rw [← fixed_marks, ← fixed_marks]
    exact e.marks _)
  have he := congrArg (fun x => x ≫ pullback.fst axis (v ≫ g₀)) (e.marks 2)
  rw [Category.assoc, hf, mark_projection, mark_projection, parameter_line,
    ← Category.assoc, ← Category.assoc] at he
  have hs : IsOpenImmersion a₀ := by
    have h₁ : (smoothBaseIso ℂ).inv ≫ (smoothOpen ℂ).ι = a₀ :=
      ((smoothBaseIso ℂ).inv_comp_eq).mpr (smoothBaseIso_base ℂ).symm
    rw [← h₁]
    infer_instance
  exact (cancel_mono a₀).mp ((cancel_mono (linePolynomialChart ℂ false)).mp he)

end WP.AlgebraicGeometry.MarkedCurves.FourChart
