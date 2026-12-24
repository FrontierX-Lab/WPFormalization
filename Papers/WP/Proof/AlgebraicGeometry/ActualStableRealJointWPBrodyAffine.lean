import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyRead

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

variable {I : Type} {W X Y : Scheme.{0}}
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {U : Set ℂ}

variable [IsAffine W] (p : W ⟶ k₀) [LocallyOfFiniteType p] {F : I → ℂ → Point W}

theorem affine_normal (l : Ultrafilter I) {B : ℝ} (ho : IsOpen U)
    (h : ∀ᶠ i in (l : Filter I), ∀ z ∈ U,
      AnalyticPoints (F i) z ∧ F i z ≫ p = 𝟙 _ ∧ bounded p B (F i z)) :
    ∃ g : ℂ → Point W, ∀ z ∈ U, AnalyticPoints g z ∧
      PointLimit (fun a : I × ℂ => F a.1 a.2) ((l : Filter I) ×ˢ 𝓝 z) (g z) := by
  have ha (r : Γ(W, ⊤)) :
      ∃ v : ℂ → ℂ, DifferentiableOn ℂ v U ∧ ∀ z ∈ U,
        Tendsto (fun a : I × ℂ => complexPointEval (F a.1 a.2) r)
          ((l : Filter I) ×ˢ 𝓝 z) (𝓝 (v z)) := by
    obtain ⟨C,hC⟩ := bound_section p r B
    apply normal (F := fun i z => complexPointEval (F i z) r) l (B := C) ho
    filter_upwards [h] with i hi
    refine ⟨fun z hz => ?_,fun z hz => hC _ (hi z hz).2.1 (hi z hz).2.2⟩
    have hr : AnalyticAt ℂ (fun y => complexPointEval (F i y) r) z :=
      (show RegularNear _ z from (hi z hz).1).self_of_nhds r
    exact hr.differentiableAt.differentiableWithinAt
  choose v hv using ha
  exact joint_limit ho v hv

theorem fixed {L : Filter I} [L.NeBot] {a : I → Point W} {u v : Point W}
    (hu : PointLimit a L u) (hv : PointLimit a L v) : u = v := by
  apply eval_injective
  exact RingHom.ext fun r => tendsto_nhds_unique (hu r) (hv r)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
