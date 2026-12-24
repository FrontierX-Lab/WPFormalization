import Papers.WP.Proof.External.Classical.ActualDualHilbertCuts

/-! A hyperplane restriction propagates finiteness of actual section spaces
without invoking any positive-degree cohomology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

open Filter
variable {P F G H : W.Modules} {d : ℕ}

variable {t : T ⟶ W} {R : Scheme.{0}} {n : ℕ}


def FiniteTwist (q : W ⟶ Spec (CommRingCat.of K)) (M : W.Modules)
    (t : T ⟶ W) (n : ℕ) : Prop :=
  Module.Finite K (globalSpace q ((powerStep (lineDual M) n).obj (directUnit t)))

theorem finite_middle {F G H : W.Modules} (s : RestrictionSequence F G H)
    (hf : Module.Finite K (globalSpace q F)) (hh : Module.Finite K (globalSpace q H)) :
    Module.Finite K (globalSpace q G) := by
  obtain ⟨f, g, w, hs⟩ := s
  let S := ShortComplex.mk f g w
  have he : Function.Exact (nativeMap q f 0) (nativeMap q g 0).rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict,
      (nativeMap_exact q S hs 0).linearMap_ker_eq]
  apply Module.Finite.of_exact he
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

theorem finite_isomorphic {F G : W.Modules} (e : F ≅ G)
    (hf : Module.Finite K (globalSpace q F)) : Module.Finite K (globalSpace q G) :=
  Module.Finite.equiv (globalIso q e)

theorem finite_cut_step [IsClosedImmersion t] (hm : HasUnitFrames M)
    {i : R ⟶ T} [IsClosedImmersion i] (e : (Scheme.Modules.pullback t).obj M ≅ ideal i)
    (h₀ : FiniteTwist q M t n) (h₁ : FiniteTwist q M (i ≫ t) (n + 1)) :
    FiniteTwist q M t (n + 1) := by
  let P := lineDual M
  let D := (Scheme.Modules.pushforward t).obj (ideal i)
  let u : (lineStep P).obj D ≅ directUnit t :=
    (lineStep P).mapIso (ideal_step hm e).some ≪≫ (dual_cancel hm (directUnit t) 1).some
  have hf : Module.Finite K (globalSpace q ((powerStep P (n + 1)).obj D)) :=
    finite_isomorphic ((powerStep P n).mapIso u.symm) h₀
  let v := ((Scheme.Modules.pushforwardComp i t).app (unit R)).symm
  have hh := finite_isomorphic (q := q) ((powerStep P (n + 1)).mapIso v) h₁
  obtain ⟨O, ho, _, ⟨u⟩⟩ := hm.dual.affine_cover
  obtain ⟨f, g, w, hs⟩ := image_sequence t (closed_ideal_sequence i)
  let S := ShortComplex.mk f g w
  exact finite_middle ⟨_, _, (S.map (powerStep P (n + 1))).zero,
    powerStep_shortExact P O ho u (n + 1) S hs⟩ hf hh

end Bivariate
end WP.NefFoundations
