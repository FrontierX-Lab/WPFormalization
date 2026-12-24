import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyJoint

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

variable [IsAffine W] (p : W ⟶ k₀) [LocallyOfFiniteType p]

def bounded (B : ℝ) (x : Point W) : Prop :=
  ∀ r ∈ (exists_gens p).choose, ‖complexPointEval x r‖ < B

theorem bound_section (r : Γ(W, ⊤)) (B : ℝ) :
    ∃ C : ℝ, ∀ x : Point W, x ≫ p = 𝟙 _ → bounded p B x → ‖complexPointEval x r‖ ≤ C := by
  have hr : r ∈ Subring.closure
      (Set.range (complexGroundScalar p) ∪ ((exists_gens p).choose : Set Γ(W, ⊤))) := by
    rw [(exists_gens p).choose_spec]
    trivial
  induction hr using Subring.closure_induction with
  | mem r h =>
    rcases h with ⟨c,rfl⟩ | h
    · exact ⟨‖c‖,fun _ hx _ => (congrArg norm (complexPointEval_scalar hx c)).le⟩
    exact ⟨B,fun _ _ hx => (hx r h).le⟩
  | zero => exact ⟨0,by simp⟩
  | one => exact ⟨1,by simp⟩
  | neg x _ hx =>
    obtain ⟨C,hC⟩ := hx
    exact ⟨C,fun t ht h => by rw [map_neg,norm_neg]; exact hC t ht h⟩
  | add x y _ _ hx hy =>
    obtain ⟨C,hC⟩ := hx
    obtain ⟨D,hD⟩ := hy
    refine ⟨C + D, fun t ht h => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC t ht h) (hD t ht h))
  | mul x y _ _ hx hy =>
    obtain ⟨C,hC⟩ := hx
    obtain ⟨D,hD⟩ := hy
    refine ⟨C * D, fun t ht h => ?_⟩
    rw [map_mul,norm_mul]
    exact mul_le_mul (hC t ht h) (hD t ht h) (norm_nonneg _)
      ((norm_nonneg _).trans (hC t ht h))

theorem bounds_open {a : I → Point W} {x : Point W} {L : Filter I}
    (h : PointLimit a L x) {B : ℝ} (hb : bounded p B x) :
    ∀ᶠ i in L, bounded p B (a i) := by
  unfold bounded
  exact (eventually_all_finset _).mpr fun r hr =>
    (h r).norm.eventually (gt_mem_nhds (hb r hr))

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
