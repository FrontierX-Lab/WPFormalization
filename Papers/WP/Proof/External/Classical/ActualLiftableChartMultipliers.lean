import Papers.WP.Proof.External.Classical.ActualSupportWiseSaturation

/-! The coefficients for which a given chart section lifts form an additive
subgroup stable under the actual section ratios. -/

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


variable (e : (lineDual P).over U ≅ (unit W).over U)
    (s : lineDual P ⟶ unit W) (g : F ⟶ G)

def chartRange (n : ℕ) : AddSubgroup Γ(G, U) :=
  ((g.val.app (op U)).hom.toAddMonoidHom.comp (chartValue e F n)).range

theorem chartRange_mul (p : lineDual P ⟶ unit W) {n : ℕ} {z : Γ(G, U)}
    (hz : z ∈ chartRange e g n) : chartRatio e p • z ∈ chartRange e g (n + 1) := by
  obtain ⟨w, rfl⟩ := hz
  refine ⟨Scheme.Modules.Hom.app ((powerStep P n).map (mulSection p F)) ⊤ w, ?_⟩
  exact (congrArg (Scheme.Modules.Hom.app g U) (chartValue_mul e F p n w)).trans
    ((g.val.app (op U)).hom.map_smul _ _)

theorem chartRange_mono (hs : s.over U = e.hom) : Monotone (chartRange e g) := by
  apply monotone_nat_of_le_succ
  intro n z hz
  have ht := chartRange_mul e g s hz
  rwa [chartRatio_one e s hs, one_smul] at ht

def liftCoefficients (v : Γ(G, U)) : AddSubgroup Γ(W, U) :=
  (⨆ n, chartRange e g n).comap (LinearMap.toSpanSingleton Γ(W, U) Γ(G, U) v).toAddMonoidHom

theorem mem_coefficients (hs : s.over U = e.hom) (v : Γ(G, U)) (a : Γ(W, U)) :
    a ∈ liftCoefficients e g v ↔ ∃ (n : ℕ) (w : Γ((powerStep P n).obj F, ⊤)),
      Scheme.Modules.Hom.app g U (chartValue e F n w) = a • v :=
  AddSubgroup.mem_iSup_of_directed (chartRange_mono e s g hs).directed_le

theorem coefficients_stable (hs : s.over U = e.hom) (v : Γ(G, U))
    (p : lineDual P ⟶ unit W) : StableAt (liftCoefficients e g v) (inverseChartRatio e p) := by
  intro a ha
  obtain ⟨n, w, hw⟩ := (mem_coefficients e s g hs v a).mp ha
  have ht := chartRange_mul e g p (show a • v ∈ chartRange e g n from ⟨w, hw⟩)
  apply (mem_coefficients e s g hs v _).mpr
  refine ⟨n + 1, ?_⟩
  rw [mul_smul]
  exact ht

theorem coefficients_killed (v : Γ(G, U)) (a : Γ(W, U)) (ha : a • v = 0) :
    a ∈ liftCoefficients e g v := by
  change a • v ∈ ⨆ n, chartRange e g n
  rw [ha]
  exact AddSubgroup.zero_mem _

end GradedSections
end WP.NefFoundations
