import Papers.WP.Proof.External.Classical.ActualArbitraryCoordinateLifts

/-! A closed immersion into the generated scheme supplies the local lift tests. -/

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


variable (t : T ⟶ W)

theorem integral_support_closed [IsIntegral T] : IntegralLineSupport t (directUnit t) := by
  refine ⟨fun _ hu => detects_closed t hu, ?_⟩
  intro V z hz v
  change t.app V z • (show Γ(T, t ⁻¹ᵁ V) from v) = (0 : Γ(T, t ⁻¹ᵁ V))
  rw [hz, zero_smul]

theorem IntegralLineSupport.hom {t : T ⟶ W} (h : IntegralLineSupport t G)
    (F : W.Modules) : IntegralLineSupport t (homSheaf W F G) := by
  refine ⟨fun _ hu => (h.1 _ hu).hom F, ?_⟩
  intro V z hz v
  change @Eq (F.over V ⟶ G.over V) (z • (show F.over V ⟶ G.over V from v)) 0
  ext J w
  let j := J.unop.hom.op
  have hy : t.app J.unop.left (W.presheaf.map j z) = 0 := by
    refine (ConcreteCategory.congr_hom (t.naturality j) z).trans ?_
    rw [ConcreteCategory.comp_apply, hz, map_zero]
  exact h.2 J.unop.left _ hy ((show F.over V ⟶ G.over V from v).val.app J w)

theorem IntegralLineSupport.twist {t : T ⟶ W} (h : IntegralLineSupport t G)
    (P : W.Modules) (n : ℕ) : IntegralLineSupport t ((powerStep P n).obj G) := by
  induction n generalizing G with
  | zero => exact h
  | succ n ih => exact ih (h.hom (lineDual P))

theorem generated_lift_chart (e : (lineDual P).over U ≅ (unit W).over U)
    (p : lineDual P ⟶ unit W) (hp : p.over U = e.hom)
    (hg : letI := (affineGroundConstants q U).hom.toAlgebra
          Algebra.adjoin K (Set.range (inverseChartRatio e)) = ⊤) :
    Subring.closure (Set.range (chartRatio e)) = ⊤ := by
  let _ := (affineGroundConstants q U).hom.toAlgebra
  let S := Set.range (inverseChartRatio e)
  change Subring.closure S = ⊤
  apply top_unique
  intro z _
  have hz : z ∈ Algebra.adjoin K S := by
    unfold S
    rw [hg]
    trivial
  exact Algebra.adjoin_induction (p := fun y _ => y ∈ Subring.closure S)
    (fun _ hy => Subring.subset_closure hy)
    (fun a => Subring.subset_closure (show affineGroundConstants q U a ∈ S from
      ⟨_, constant_ratio_section q e p hp a⟩))
    (fun _ _ _ _ => (Subring.closure S).add_mem)
    (fun _ _ _ _ => (Subring.closure S).mul_mem) hz

theorem closed_lifts [IsClosedImmersion t] (hg : HasGeneratedCharts q (lineDual P)) :
    LocalSectionLifts t P (WP.Geometry.SectionConormal.evaluation t) := by
  intro x
  obtain ⟨V, hx, hv, p, d, he, hy⟩ := hg (t x)
  refine ⟨V, hx, p, d, he, ?_⟩
  intro z
  obtain ⟨a, ha⟩ := t.app_surjective V hv z
  obtain ⟨n, w, hw⟩ := homogenize_chart d p he (generated_lift_chart d p he hy) a
  exact ⟨n, w, (congrArg (t.app V) hw).trans ha⟩

end GradedSections
end WP.NefFoundations
