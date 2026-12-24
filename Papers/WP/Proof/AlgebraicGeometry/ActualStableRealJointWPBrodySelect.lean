import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyScale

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

theorem select {a : ℂ → Point X} {P : Point X → Prop} {N : ℝ} (hN : 1 ≤ N)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, Plot a z ∧ P (a z) ∧ ∃ j, a z ∈ A.region p j B)
    {s : ℝ} (hs : 0 < s) (hs' : N * s < 1)
    (he : ∀ j, ¬ ∀ w ∈ ball (0 : ℂ) s, a w ∈ A.region p j B) :
    ∃ b : ℂ → Point X,
      (∀ j, ¬ ∀ w ∈ ball (0 : ℂ) 1, b w ∈ A.region p j B) ∧
      ∀ z ∈ ball (0 : ℂ) (N / 2), ∃ j, ∀ w ∈ ball z (1 / 2 : ℝ),
        Plot b w ∧ P (b w) ∧ b w ∈ A.region p j B := by
  let V := fun j => a ⁻¹' A.region p j B
  have hc : closedBall (0 : ℂ) 1 ⊆ ⋃ j, interior (V j) := by
    intro z hz
    obtain ⟨hp,_,j,hj⟩ := h z hz
    exact Set.mem_iUnion.mpr ⟨j,mem_interior_iff_mem_nhds.mpr
      (A.region_open p j hp hj)⟩
  obtain ⟨x,r,hr,hx,hx',hy⟩ := recenter V N hN hc hs hs' (fun j h' =>
    he j fun _ hw => h' hw)
  refine ⟨fun t => a (expand x r t),?_,?_⟩
  · intro j hj
    apply hx' j
    intro y h₀
    obtain ⟨w,hw,rfl⟩ := unit_surj hr h₀
    exact hj w hw
  intro z hz
  have hz' := expand_zero (x := x) hr hz
  rw [div_mul_eq_mul_div] at hz'
  obtain ⟨j,hj⟩ := hy _ hz'
  refine ⟨j,fun w hw => ?_⟩
  have hw' := expand_mem (x := x) hr hw
  rw [one_div,inv_mul_eq_div] at hw'
  have hm : expand x r w ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_ball] at hw' hz'
    rw [mem_closedBall]
    rw [← dist_zero_right] at hx
    linarith [dist_triangle (expand x r w) (expand x r z) x,
      dist_triangle (expand x r w) x 0,mul_le_mul_of_nonneg_right hN hr.le]
  exact ⟨(h _ hm).1.expand_disk,(h _ hm).2.1,hj hw'⟩

end Panels

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
