import Papers.WP.Proof.External.Classical.ActualTailLinearFunctional

/-! Compute a difference of actual ranks by the degree zero part of the
long exact sequence. No cohomology above degree one occurs. -/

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

variable (q : W ⟶ Spec (CommRingCat.of K)) (P : W.Modules)

def hilbert (F : W.Modules) (n : ℕ) : ℝ :=
  Module.finrank K (globalSpace q ((powerStep P n).obj F))

theorem hilbert_iso {F G : W.Modules} (e : F ≅ G) : hilbert q P F = hilbert q P G := by
  funext n
  exact congrArg Nat.cast (globalIso q ((powerStep P n).mapIso e)).finrank_eq

theorem hilbert_point {P : W.Modules} (hp : HasUnitFrames P)
    (t : T ⟶ W) [IsClosedImmersion t] [IsFinite (t ≫ q)] (n : ℕ) :
    hilbert q P (directUnit t) n = ((t ≫ q).finrank default : ℝ) := by
  let C : SurfacePointCut q := ⟨T, t, inferInstance, inferInstance⟩
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hp.affine_cover
  let d := globalIso q (powerStep_point P O ho e C n).some
  let a := d.trans (nativePointFunctions C)
  exact congrArg Nat.cast (a.finrank_eq.trans C.functions_finite_rank.2)

theorem global_onto (S : ShortComplex W.Modules) (hs : S.ShortExact)
    (hv : Subsingleton (actualNativeAffineModuleCohomology q S.X₁ 1)) :
    Function.Surjective (nativeMap q S.g 0) :=
  fun y => (nativeMap_boundary_exact q S hs 0 y).mp (Subsingleton.elim _ _)

theorem hilbert_difference {P : W.Modules} (hp : HasUnitFrames P)
    {F G H : W.Modules} (h : RestrictionSequence F G H) (n : ℕ)
    (hf : Module.Finite K (globalSpace q ((powerStep P n).obj G)))
    (hv : Subsingleton (actualNativeAffineModuleCohomology q ((powerStep P n).obj F) 1)) :
    hilbert q P H n = hilbert q P G n - hilbert q P F n := by
  obtain ⟨f, g, w, hs⟩ := h
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hp.affine_cover
  let S := ShortComplex.mk f g w
  let R := S.map (powerStep P n)
  have hs' := powerStep_shortExact P O ho e n S hs
  have he := global_rank_step q R hs' hf
  rw [LinearMap.range_eq_top.mpr (global_onto q R hs' hv), finrank_top] at he
  have hh : hilbert q P G n = hilbert q P F n + hilbert q P H n :=
    (congrArg (Nat.cast : ℕ → ℝ) he).trans (Nat.cast_add _ _)
  rw [hh, add_sub_cancel_left]

end Bivariate
end WP.NefFoundations
