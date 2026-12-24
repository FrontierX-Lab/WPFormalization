import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneAnnulusBound

/-! Every sufficiently wide cutoff gives the signed branch on nearby fibre disks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

open Forget.Fibre.Division
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : E × ℂ → ℝ} {c d : E × ℂ → ℂ} {x y : E} {z : ℂ}
    {w f : ℂ → ℝ} {φ : ℝ → ℝ} {P S R B : ℝ} {q : E → ℂ}

variable {a b : E × ℂ → ℂ} {positive : Bool}

theorem branch_near (hp : 0 < P) (hs : P < S)
    (hm : Continuous m) (hq : ContinuousAt q x) (hx : q x = 0)
    (ha : ∀ z ∈ closedBall (0 : ℂ) R, ContinuousAt a (x, z))
    (hb : ∀ z ∈ closedBall (0 : ℂ) R, ContinuousAt b (x, z))
    (hc : UnitNear c x R) (hd : UnitNear d x R)
    (he : ∀ᶠ y in 𝓝 x, Divided positive a b c d q y R) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∀ (w f : ℂ → ℝ) (φ : ℝ → ℝ), Retains φ B →
      tsupport w ⊆ ball (0 : ℂ) R → (∀ z ∈ closedBall (q y) S, w =ᶠ[𝓝 z] 1) →
      Clipped w f φ (raw m a b) y → Branch positive w (Relative.restrict y m) f (q y) P S := by
  have hu (z) (hz : z ∈ closedBall (0 : ℂ) R) (hn : z ≠ 0) :
      ContinuousAt (raw m a b) (x, z) := by
    obtain ⟨h₁,h₂,_⟩ := he.self_of_nhds.off hz (hc.self_of_nhds _ hz).2
      (hd.self_of_nhds _ hz).2 (by rwa [hx,sub_zero])
    exact raw_regular hm.continuousAt (ha _ hz) (hb _ hz) h₁ h₂
  obtain ⟨B,hB⟩ := annulus_bound hp hq hx _ hu
  refine ⟨B,?_⟩
  filter_upwards [hB,hc,hd,he] with y hy hc' hd' he' w f φ hφ hw hh hf
  refine Branch.of_factored (c := fun z => c (y, z)) (d := fun z => d (y, z)) hp hs hh
    (fun z hz => vertical_unit (hc' z (ball_subset_closedBall (hw hz))))
    (fun z hz => vertical_unit (hd' z (ball_subset_closedBall (hw hz)))) ?_
  intro z hz hn
  have hq' : z ≠ q y := sub_ne_zero.mp (norm_pos_iff.mp (hp.trans hn))
  filter_upwards [hf.read hφ hz (hy z (hw hz) hn),
    isOpen_ball.eventually_mem (hw hz),continuousAt_id.eventually_ne hq'] with l hl hl' ht
  have ht' := ball_subset_closedBall hl'
  obtain ⟨hn₁,hn₂,hn₃⟩ := he'.off ht' (hc' _ ht').2 (hd' _ ht').2 (sub_ne_zero.mpr ht)
  rw [hl,raw,ite_eq_right (not_or.mpr ⟨hn₁,hn₂⟩),hn₃]
  rfl

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
