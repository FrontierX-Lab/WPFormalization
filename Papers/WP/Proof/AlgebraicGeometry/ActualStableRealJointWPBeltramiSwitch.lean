import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiMovingLift

/-! Comparison of two displacements fixing the same punctures. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
open scoped UpperHalfPlane

theorem switch_bump {p : ℍ → ℂ} (hp : IsCoveringMap (rangeFactorization p))
    {φ ψ : ℂ → ℂ} (hs : HasCompactSupport φ) (hc : ContDiff ℝ 1 φ)
    (hs' : HasCompactSupport ψ) (hc' : ContDiff ℝ 1 ψ)
    (ha : ∀ z, z ∉ range p → φ z = ψ z) :
    ∃ j : ℂ → ℍ ≃ₜ ℍ, (∀ u, ContinuousAt (fun v : ℂ × ℍ => j v.1 v.2) (0, u)) ∧
      (∀ u, j 0 u = u) ∧ (∀ t u, φ (p u) = ψ (p u) → j t u = u) ∧
      ∀ᶠ t in 𝓝 0, ∀ u, p (j t u) + t * φ (p (j t u)) = p u + t * ψ (p u) := by
  obtain ⟨e, he⟩ := perturbation hs hc
  obtain ⟨f, hf⟩ := perturbation hs' hc'
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (eventually_eventually_nhds.mpr (he.and hf))
  let D := ball (0 : ℂ) r
  let _ : ContractibleSpace ↥D :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hr⟩
  let _ : LocallyPathConnectedSpace ↥D := isOpen_ball.locallyPathConnectedSpace
  let a : ↥D := ⟨0, mem_ball_self hr⟩
  let c (y : ↥D) := (f y).trans (e y).symm
  have hd (y : ↥D) := h y.property
  have hu (y : ↥D) (w : ℂ) (hw : φ w = ψ w) : c y w = w := by
    change (e y).symm (f y w) = w
    rw [Homeomorph.symm_apply_eq, (hd y).self_of_nhds.1.1 w, (hd y).self_of_nhds.2.1 w, hw]
  have h₀ (w : ℂ) : c a w = w := by
    change (e a).symm (f a w) = w
    rw [Homeomorph.symm_apply_eq, (hd a).self_of_nhds.1.1 w, (hd a).self_of_nhds.2.1 w]
    simp [a]
  have hm : Continuous (fun v : ↥D × ℂ => c v.1 v.2) := by
    rw [continuous_iff_continuousAt]
    intro v
    have hi := inverse_near (x := (v.1 : ℂ)) (t := id) (e := e) (φ := φ)
      continuousAt_id ((hd v.1).mono fun _ t => t.1) (f v.1 v.2)
    have hk : Continuous (fun z : ↥D × ℂ => f z.1 z.2) := by
      simp_rw [show ∀ (t : ↥D) w, f t w = w + t.val * ψ w from
        fun t => (hd t).self_of_nhds.2.1]
      exact continuous_snd.add ((continuous_subtype_val.comp continuous_fst).mul
        (hc'.continuous.comp continuous_snd))
    exact hi.comp (f := fun z : ↥D × ℂ => (z.1.val, f z.1 z.2)) (x := v)
      (((continuous_subtype_val.comp continuous_fst).prodMk hk).continuousAt)
  obtain ⟨j, hj, hj₀, hjp, hjf⟩ := moving_lift a hp c hm h₀ fun t z hz => hu t z (ha z hz)
  classical
  let u (t : ℂ) : ↥D := if ht : t ∈ D then ⟨t, ht⟩ else a
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℂ), (u t).val = t := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with t ht
    exact congrArg Subtype.val (dite_eq_left (c := t ∈ D) ht)
  have h₂ : ContinuousAt u 0 :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_id.congr
      (h₁.mono fun _ h' => h'.symm))
  refine ⟨j ∘ u, fun w => hj.continuousAt.comp
    (f := fun v : ℂ × ℍ => (u v.1, v.2)) (x := (0, w))
    ((h₂.comp (g := u) (f := Prod.fst) (x := ((0 : ℂ), w)) continuousAt_fst).prodMk
      continuousAt_snd), ?_, fun t w hw => hjf w (fun y => hu y _ hw) (u t), ?_⟩
  · rw [Function.comp_apply, show u 0 = a from Subtype.ext h₁.self_of_nhds]
    exact hj₀
  filter_upwards [h₁] with t ht w
  have hq := hjp (u t) w
  change p (j (u t) w) = (e (u t)).symm (f (u t) (p w)) at hq
  rw [Homeomorph.eq_symm_apply, (hd _).self_of_nhds.1.1, (hd _).self_of_nhds.2.1, ht] at hq
  exact hq

end WP.Analysis.PlanarRegularity.Beltrami
