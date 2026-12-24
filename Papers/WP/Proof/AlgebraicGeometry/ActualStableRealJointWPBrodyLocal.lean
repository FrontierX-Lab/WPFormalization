import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyChange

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

variable (A : Panels X) (p : X ⟶ k₀) [LocallyOfFiniteType p]
variable {F : I → ℂ → Point X} {B : ℝ}

local notation "family" => fun t : I × ℂ => F (Prod.fst t) (Prod.snd t)

theorem limit_disk (l : Ultrafilter I) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ i in (l : Filter I), ∃ j, ∀ w ∈ ball z r,
      Plot (F i) w ∧ F i w ≫ p = 𝟙 _ ∧ F i w ∈ A.region p j B) :
    ∃ a : ℂ → Point X, Plot a z ∧
      ∀ᶠ w in 𝓝 z, Converges (family) ((l : Filter I) ×ˢ 𝓝 w) (a w) := by
  obtain ⟨j,hj⟩ := frequently_exists.mp h.frequently
  obtain ⟨a,b,hb,ha⟩ := A.extract p l j isOpen_ball ⟨z,mem_ball_self hr⟩
    (Ultrafilter.frequently_iff_eventually.mp hj)
  refine ⟨fun w => a w ≫ A.incl j,⟨A.dom j,inferInstance,A.incl j,a,
    (ha z (mem_ball_self hr)).1,Eventually.of_forall fun _ => rfl⟩,?_⟩
  filter_upwards [ball_mem_nhds z hr] with w hw
  refine ⟨A.dom j,inferInstance,A.incl j,_,_,(ha w hw).2,rfl,?_⟩
  filter_upwards [hb.prod_mk (isOpen_ball.eventually_mem hw)] with t ht
  exact ht.1 _ ht.2

theorem limit_entire (l : Ultrafilter I) (f : X ⟶ Y) [IsAffine Y] [IsSeparated f]
    (h : ∀ z : ℂ, ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in (l : Filter I), ∃ j, ∀ w ∈ ball z r,
      Plot (F i) w ∧ F i w ≫ p = 𝟙 _ ∧ F i w ∈ A.region p j B) :
    ∃ g : ℂ → Point X, ∀ z, Plot g z ∧
      Converges (family) ((l : Filter I) ×ˢ 𝓝 z) (g z) := by
  have hh (z : ℂ) : ∃ a : ℂ → Point X, Plot a z ∧
      ∀ᶠ w in 𝓝 z, Converges (family) ((l : Filter I) ×ˢ 𝓝 w) (a w) := by
    obtain ⟨r,hr,hr'⟩ := h z
    exact A.limit_disk p l hr hr'
  choose a ha he using hh
  refine ⟨fun z => a z z,fun z => ⟨?_,(he z).self_of_nhds⟩⟩
  obtain ⟨T,hT,j,b,hb,hb'⟩ := ha z
  refine ⟨T,hT,j,b,hb,?_⟩
  filter_upwards [he z,hb'] with w hw hw'
  rw [hw']
  have ht : Tendsto (fun i : I => (i,w)) (l : Filter I) ((l : Filter I) ×ˢ 𝓝 w) :=
    tendsto_id.prodMk tendsto_const_nhds
  exact Converges.unique f (hw.along ht) ((he w).self_of_nhds.along ht)

end Panels

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
