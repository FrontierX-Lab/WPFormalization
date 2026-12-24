import Papers.WP.Proof.External.Classical.ActualHilbertIntegralFlag

/-! Geometry of the final two curves and the iterated pullback to a point cut. -/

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


variable [IsProper q]

theorem Window.mixed_slice [CharZero K] [IsAlgClosed K] [Uncountable K] [IsIntegral W]
    (h : Window q P L M (𝟙 W) n d) (hp : HasUnitFrames P)
    (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    (hW : topologicalKrullDim W ≤ ↑d)
    {a b : ℕ} (he : a + b + 2 = d)
    (hn : diff (ranks q P L M n) (a + 1) (b + 1) ≠ 0) :
    MixedCartierFlagSlice q L M a b := by
  obtain ⟨T, t, f, hi, ht⟩ := h.integral_flag hp hl hm hW a b 0 0 he hn
  let _ := f.flag.isClosedImmersion
  obtain ⟨hc, hr⟩ := h.follow hp hl.cover.frames hm.cover.frames f he
  have ht' : 1 < topologicalKrullDim T := by
    apply hc.above_curve hp hl.cover hm.cover (x := 0) (y := 0) le_rfl
    rw [hr _ _ le_rfl]
    exact hn
  obtain ⟨R, i, ir, ci, _, ⟨di⟩, dr⟩ :=
    IntegralSectionsAboveCurve.cut hl.integral_sections (q := q) (t := t) (n := 1) ht' ht
  obtain ⟨S, j, isS, cj, _, ⟨dj⟩, ds⟩ :=
    IntegralSectionsAboveCurve.cut hm.integral_sections (q := q) (t := t) (n := 1) ht' ht
  have hc' : HasGeneratedCharts (t ≫ q) ((Scheme.Modules.pullback t).obj M) := by
    intro u
    obtain ⟨V, hv, e⟩ := hm (t u)
    exact ⟨t ⁻¹ᵁ V, hv, e.restrict t⟩
  exact .of_two_curves f hl.cover.frames hm.cover.frames i j (by simpa using dr)
    (by simpa using ds) di dj (hl.cover.pullback t).generated hc'

omit [IsProper q] in
theorem terminal_ideal {D : T.Modules} {i : R ⟶ T} [IsClosedImmersion i]
    (u : (Scheme.Modules.pullback t).obj M ≅ lineDual D) {X : SurfacePointCut (t ≫ q)}
    (p : CartierPoint i D X) :
    ∃ v : X.terminal ⟶ R, IsClosedImmersion v ∧ v ≫ i = X.i ∧ CartierEquations v ∧
      Nonempty ((Scheme.Modules.pullback (i ≫ t)).obj M ≅ ideal v) := by
  obtain ⟨B, a, v, w, ha, hv, H, he, ea, ev, ⟨e⟩⟩ := p
  have hk : v.ker = a.ker.comap i := by
    rw [← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion a i
  let _ := cartierBeta_isIso_of_regular_local_equations a v i w H.w hk ea ev
  exact ⟨v, hv, he, ev, ⟨((Scheme.Modules.pullbackComp i t).app M).symm ≪≫
    (Scheme.Modules.pullback i).mapIso (u ≪≫ e) ≪≫
    asIso (WP.Geometry.SectionConormal.Comparison.beta a v i w H.w)⟩⟩

end Bivariate
end WP.NefFoundations
