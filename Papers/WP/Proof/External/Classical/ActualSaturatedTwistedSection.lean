import Papers.WP.Proof.External.Classical.ActualChartSectionAlternative

/-! A cover by charts admitting lifts implies lifting after a power
of every section, including sections that vanish along the support. -/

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


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


def IntegralLineSupport (t : T ⟶ W) (G : W.Modules) : Prop :=
  (∀ V : W.Opens, Nonempty (t ⁻¹ᵁ V) → Detects V G) ∧
  ∀ (V : W.Opens) (z : Γ(W, V)), t.app V z = 0 → ∀ v : Γ(G, V), z • v = 0

def LocalSectionLifts (t : T ⟶ W) (P : W.Modules) (g : F ⟶ G) : Prop :=
  ∀ x : T, ∃ (V : W.Opens) (_ : t x ∈ V) (p : lineDual P ⟶ unit W)
    (d : (lineDual P).over V ≅ (unit W).over V), p.over V = d.hom ∧ ChartLifts d g

variable (q : W ⟶ Spec (CommRingCat.of K))
    (hp : HasUnitFrames P) [IsIntegral T] (t : T ⟶ W) [IsProper (t ≫ q)]
    (g : F ⟶ G)

include hp in
theorem lift_denominator (hd : IntegralLineSupport t G) (hl : LocalSectionLifts t P g)
    [Nonempty (t ⁻¹ᵁ U)] (e : (lineDual P).over U ≅ (unit W).over U)
    (s : lineDual P ⟶ unit W) (hs : s.over U = e.hom)
    (n : ℕ) (v : globalSpace q ((powerStep P n).obj G)) :
    ∃ (m : ℕ) (w : globalSpace q ((powerStep P m).obj F)),
      Scheme.Modules.Hom.app g U (readSection q e F m w) = readSection q e G n v := by
  let z := readSection q e G n v
  have h₁ : (1 : Γ(W, U)) ∈ liftCoefficients e g z := by
    apply support_saturation q t e s hs _
      (fun a ha => coefficients_killed e g z a (hd.2 U a ha z))
      (coefficients_stable e s g hs z)
    intro x
    obtain ⟨V, hx, p, d, he, h⟩ := hl x
    obtain ⟨k, hk⟩ := coefficient_power q e hp s hs g n v p d he (hd.1 V ⟨⟨x, hx⟩⟩) h
    exact ⟨V, hx, p, d, k, he, hk⟩
  obtain ⟨m, y, hy⟩ := (mem_coefficients e s g hs z _).mp h₁
  obtain ⟨w, rfl⟩ := (nativeSections q _).surjective y
  exact ⟨m, w, hy.trans (one_smul _ z)⟩

end GradedSections
end WP.NefFoundations
