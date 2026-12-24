import Papers.WP.Proof.AlgebraicGeometry.ProjectiveLineNativeDerivedH1
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedFibreAcyclicPatch

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.RelativeP1 ConicContraction
open Opposite

open Generic

variable {K : Type} [Field K] (φ : R →+* K) {p : S ⟶ Spec (CommRingCat.of R)}

section
variable [Algebra ℂ R]

/-- The original finite sequence of modifications preserves scalar functions
and native H¹ vanishing on any field fibre. -/
theorem Chain.cohomology {f : Y ⟶ S} (h : Chain p f)
    {t : T ⟶ S} {u : T ⟶ Spec (CommRingCat.of K)}
    (hT : IsPullback t u p (Spec.map (CommRingCat.ofHom φ))) [IsProper u]
    (h₀ : IsIso u.appTop) (h₁ : Acyclic T) :
    ∃ (V : Scheme.{0}) (v : V ⟶ Y) (w : V ⟶ Spec (CommRingCat.of K)),
      IsPullback v w (f ≫ p) (Spec.map (CommRingCat.ofHom φ)) ∧ IsIso w.appTop ∧
        Acyclic V := by
  induction h generalizing T with
  | refl => rw [Category.id_comp]; exact ⟨T,t,u,hT,h₀,h₁⟩
  | @step S Y p _ s F d _ _ D g _ ih =>
    have := D.proper F.cover
    have hc := IsPullback.of_hasPullback D.down t
    have hp := Clean.patch φ F d D hT hc
    obtain ⟨ha,hb⟩ := Clean.clean hp h₀ h₁
    rw [Category.assoc]
    exact ih (hc.paste_vert hT) ha hb

end

theorem line_cohomology (σ : ℂ[X] →+* K) :
    IsIso (toBase ℂ K σ).appTop ∧ Acyclic (Line ℂ K σ) := by
  constructor
  · have hb := GroundSections.constants_bijective_of_iso (absolute σ)
      _ _ (absolute_ground σ) (ProjectiveLineSections.constants_bijective K)
    have : IsIso ((Scheme.ΓSpecIso _).inv ≫ (toBase ℂ K σ).appTop) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hb
    exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso _).inv _
  · exact (nativeStructureCohomologyAddIso (absolute σ) 1).toEquiv.subsingleton_congr.mp
      (line_native_H1_subsingleton K)

namespace Model

variable {I : Type} [Algebra ℂ R] {x : I → R} {ρ : ℂ[X] →+* R} (D : Model ρ x)

/-- Every field fibre has exactly the original scalar functions and trivial native H¹. -/
theorem cohomology (y : Spec (CommRingCat.of K) ⟶ B) :
    IsIso (pullback.snd D.projection y).appTop ∧ Acyclic (pullback D.projection y) := by
  let ψ : R →+* K := (Spec.preimage y).hom
  have hy : Spec.map (CommRingCat.ofHom ψ) = y := Spec.map_preimage y
  have hs := line_square ρ ψ
  have := line_proper K (ψ.comp ρ)
  obtain ⟨ha,hb⟩ := line_cohomology (ψ.comp ρ)
  obtain ⟨V,v,w,hw,h₀,h₁⟩ := D.steps.cohomology ψ hs ha hb
  rw [hy] at hw
  constructor
  · change IsIso (pullback.snd (D.down ≫ toBase ℂ R ρ) y).appTop
    rw [← hw.isoPullback_inv_snd, Scheme.Hom.comp_appTop]
    infer_instance
  · exact (nativeStructureCohomologyAddIso hw.isoPullback 1).toEquiv.subsingleton_congr.mpr h₁

end Model

end WP.AlgebraicGeometry.MarkedCurves.SepTree
