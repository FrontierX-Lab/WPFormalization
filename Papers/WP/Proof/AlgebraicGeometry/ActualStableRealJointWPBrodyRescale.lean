import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyEntire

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

namespace Panels

variable (A : Panels X) (f : X ⟶ Y) [IsAffine Y] [IsProper f]
    (q : Y ⟶ k₀) [LocallyOfFiniteType q]
local notation "p" => f ≫ q

variable {l : Ultrafilter I} {P : I → Point X → Prop} {B : ℝ}
    {u : I → Point Y} {v : Point Y} {N : I → ℝ}

theorem rescale {D : I → ℂ → Point X} (hv : PointLimit u l v)
    (hc : ∀ t : Rational (p), t.val ≫ f = v → ∃ j, t.val ∈ A.region (p) j B)
    (hN : Tendsto N (l : Filter I) atTop)
    (h : ∀ᶠ i in (l : Filter I),
      (∀ z ∈ closedBall (0 : ℂ) 1, Plot (D i) z ∧
        (D i z ≫ (p) = 𝟙 _ ∧ D i z ≫ f = u i ∧ P i (D i z)) ∧
        ∃ j, D i z ∈ A.region (p) j B) ∧
      ∃ s : ℝ, 0 < s ∧ N i * s < 1 ∧
        ∀ j, ¬ ∀ w ∈ ball (0 : ℂ) s, D i w ∈ A.region (p) j B) :
    ∃ (F : I → ℂ → Point X) (g : ℂ → Point X), (∃ z, g z ≠ g 0) ∧
      ∀ z, Plot g z ∧ g z ≫ f = v ∧
        Converges (fun t : I × ℂ => F t.1 t.2) ((l : Filter I) ×ˢ 𝓝 z) (g z) ∧
        ∀ᶠ i in (l : Filter I), ∀ w ∈ ball z (1 / 2 : ℝ), Plot (F i) w ∧ P i (F i w) := by
  let H (i : I) (b : ℂ → Point X) :=
    (∀ j, ¬ ∀ w ∈ ball (0 : ℂ) 1, b w ∈ A.region (p) j B) ∧
    ∀ z ∈ ball (0 : ℂ) (N i / 2), ∃ j, ∀ w ∈ ball z (1 / 2 : ℝ),
      Plot b w ∧ (b w ≫ (p) = 𝟙 _ ∧ b w ≫ f = u i ∧ P i (b w)) ∧
        b w ∈ A.region (p) j B
  have hh : ∀ᶠ i in (l : Filter I), ∃ b, H i b := by
    filter_upwards [h,hN.eventually (eventually_ge_atTop 1)] with i hi hi'
    obtain ⟨hd,s,hs,hs',he⟩ := hi
    exact A.select (p) (P := fun t => t ≫ (p) = 𝟙 _ ∧ t ≫ f = u i ∧ P i t)
      hi' hd hs hs' he
  let _ : Nonempty (ℂ → Point X) := ⟨D (Filter.nonempty_of_neBot (l : Filter I)).some⟩
  let F i := Classical.epsilon (H i)
  have hF : ∀ᶠ i in (l : Filter I), H i (F i) := hh.mono fun _ hi => Classical.epsilon_spec hi
  refine ⟨F,A.entire f q hv hc (F := F) (P := P) (hF.mono fun _ hi => hi.1) ?_⟩
  intro z
  filter_upwards [hF,hN.eventually (eventually_gt_atTop (2 * ‖z‖))] with i hi hi'
  exact hi.2 z (mem_ball.mpr (by rw [dist_zero_right]; linarith))

end Panels

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
