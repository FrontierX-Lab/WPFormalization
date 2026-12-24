import Papers.WP.Proof.Critical.PantsClusterEmbedding
import Papers.WP.Proof.Critical.ShortConfigurationIntrinsicSimpleLift

/-! An internal simple multicurve of an actual intrinsic piece projects to
the same ambient simple multicurve. Injectivity is proved on this family;
there is no global primitiveProjection-injective assumption on cut cuffs. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.CommonBoundary
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Critical.PantsCluster WP.Critical.ShortConfiguration
open scoped Classical BigOperators

lemma interior_primitive_projection_simple {B : BorderedGeometry.{u,v}}
    (Q : IntrinsicPiece B) (beta : Q.model.curves.Primitive)
    (hs : SimpleTrace Q.model beta)
    (hint : Q.model.curves.trace beta ⊆ intrinsicInterior Q.model) :
    SimpleTrace B (Q.primitiveProjection beta) := by
  have hcomp : InjOn (fun t => Q.point (curveParam Q.model beta t))
      (Ico 0 (Q.model.curves.length beta)) := by
    intro s hs0 t ht0 he
    exact hs hs0 ht0 (Q.interior_injective
      (hint (by rw [←curveParam_range]; exact mem_range_self s))
      (hint (by rw [←curveParam_range]; exact mem_range_self t)) he)
  have hp : Function.Periodic (fun t => Q.point (curveParam Q.model beta t))
      (Q.model.curves.length beta) := (curveParam_periodic Q.model beta).comp Q.point
  have hell : 0 < Q.model.curves.length beta :=
    (Q.model.curves.representative beta).period_pos
  obtain ⟨phase, reverse, hm⟩ := Q.axis_map beta
  unfold SimpleTrace
  rw [Q.length_preserved beta]
  cases reverse with
  | false =>
    have hh := periodic_injOn_ico_phase _ _ hell hp hcomp (-phase) false
    have he (t : ℝ) : Q.point (curveParam Q.model beta (-phase + t)) =
        curveParam B (Q.primitiveProjection beta) t := by
      rw [hm]
      simp only [Bool.false_eq_true, ite_false]
      congr 1
      ring
    simpa only [Bool.false_eq_true, ite_false, he] using hh
  | true =>
    have hh := periodic_injOn_ico_phase _ _ hell hp hcomp phase true
    have he (t : ℝ) : Q.point (curveParam Q.model beta (phase - t)) =
        curveParam B (Q.primitiveProjection beta) t := by
      rw [hm]
      simp only [ite_true]
      congr 1
      ring
    simpa only [ite_true, he] using hh

lemma interior_projected_traces_disjoint {B : BorderedGeometry.{u,v}}
    (Q : IntrinsicPiece B) (beta gamma : Q.model.curves.Primitive)
    (hb : Q.model.curves.trace beta ⊆ intrinsicInterior Q.model)
    (hg : Q.model.curves.trace gamma ⊆ intrinsicInterior Q.model)
    (hd : Disjoint (Q.model.curves.trace beta) (Q.model.curves.trace gamma)) :
    Disjoint (B.curves.trace (Q.primitiveProjection beta))
      (B.curves.trace (Q.primitiveProjection gamma)) := by
  rw [intrinsicPiece_trace_projection Q, intrinsicPiece_trace_projection Q]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have hyx : y = x := Q.interior_injective (hg hy) (hb hx) he
  exact Set.disjoint_left.mp hd hx (hyx ▸ hy)

theorem internal_multicurve_projection {B : BorderedGeometry.{u,v}}
    (Q : IntrinsicPiece B) (F : Finset Q.model.curves.Primitive)
    (hs : ∀ beta ∈ F, SimpleTrace Q.model beta)
    (hint : ∀ beta ∈ F, Q.model.curves.trace beta ⊆ intrinsicInterior Q.model)
    (hd : ∀ beta ∈ F, ∀ gamma ∈ F, beta ≠ gamma →
      Disjoint (Q.model.curves.trace beta) (Q.model.curves.trace gamma)) :
    InjOn Q.primitiveProjection (F : Set Q.model.curves.Primitive) ∧
    (∀ c ∈ F.image Q.primitiveProjection, SimpleTrace B c) ∧
    (∀ c ∈ F.image Q.primitiveProjection, ∀ d ∈ F.image Q.primitiveProjection, c ≠ d →
      Disjoint (B.curves.trace c) (B.curves.trace d)) ∧
    (∑ c ∈ F.image Q.primitiveProjection, B.curves.length c) =
      ∑ beta ∈ F, Q.model.curves.length beta := by
  have hi : InjOn Q.primitiveProjection (F : Set Q.model.curves.Primitive) := by
    intro beta hb gamma hg he
    by_contra hne
    have hdis := interior_projected_traces_disjoint Q beta gamma
      (hint beta hb) (hint gamma hg) (hd beta hb gamma hg hne)
    rw [he] at hdis
    exact (primitive_trace_nonempty B _).ne_empty (disjoint_self.mp hdis)
  refine ⟨hi, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨beta, hb, rfl⟩ := Finset.mem_image.mp hc
    exact interior_primitive_projection_simple Q beta (hs beta hb) (hint beta hb)
  · intro c hc d hd0 hne
    obtain ⟨beta, hb, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨gamma, hg, rfl⟩ := Finset.mem_image.mp hd0
    exact interior_projected_traces_disjoint Q beta gamma (hint beta hb) (hint gamma hg)
      (hd beta hb gamma hg (fun he => hne (congrArg Q.primitiveProjection he)))
  · rw [Finset.sum_image (fun beta hb gamma hg he => hi hb hg he)]
    exact Finset.sum_congr rfl (fun beta _ => Q.length_preserved beta)

end WP.V5.CommonBoundary
