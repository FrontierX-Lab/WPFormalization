import Papers.WP.Proof.Local.T0.RootedHolonomyWindows
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.Set.Card

/-! v5 App. T uniform primitive bound: the actual thick-root branch.
No Margulis or thin-root conclusion is postulated here. The compact-net bound
is uniform in the subgroup and applies even to all bounded-displacement elements. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane

namespace WP.V5.RootedHolonomy

/-- Compact packing via a single finite δ-net, uniform over all separated subsets. -/
theorem totallyBounded_uniform_card_bound {X : Type*} [PseudoMetricSpace X]
    (S : Set X) (hS : TotallyBounded S) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ A : Set X, A ⊆ S →
      A.Pairwise (fun x y => 2 * δ ≤ dist x y) → A.Finite ∧ A.ncard ≤ M := by
  classical
  obtain ⟨C, hC, hcover⟩ := Metric.totallyBounded_iff.mp hS δ hδ
  have hc : ∀ x ∈ S, ∃ c ∈ C, dist x c < δ := by
    intro x hx
    obtain ⟨c, hcx⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hc, hxc⟩ := mem_iUnion.mp hcx
    exact ⟨c, hc, hxc⟩
  let f : X → X := fun x => if hx : x ∈ S then (hc x hx).choose else x
  have hf : ∀ x ∈ S, f x ∈ C ∧ dist x (f x) < δ := by
    intro x hx
    simpa [f, hx] using (hc x hx).choose_spec
  refine ⟨C.ncard, ?_⟩
  intro A hAS hsep
  have hfA : MapsTo f A C := fun x hx => (hf x (hAS hx)).1
  have hinj : InjOn f A := by
    intro x hx y hy heq
    by_contra hne
    have hxy := hsep hx hy hne
    have hxδ := (hf x (hAS hx)).2
    have hyδ := (hf y (hAS hy)).2
    have htri := dist_triangle x (f x) y
    rw [heq] at hxδ
    rw [heq, dist_comm (f y) y] at htri
    linarith
  exact ⟨Finite.of_injOn hfA hinj hC, ncard_le_ncard_of_injOn f hfA hinj hC⟩

/-- The normal thick-root displacement hypothesis separates the ACTUAL orbit points. -/
lemma orbit_separated_of_thick (Γ : Subgroup G) (δ : ℝ)
    (hthick : ∀ a ∈ Γ, a ≠ 1 → 2 * δ ≤ dist UpperHalfPlane.I (a • UpperHalfPlane.I))
    {a b : G} (ha : a ∈ Γ) (hb : b ∈ Γ) (hne : a ≠ b) :
    2 * δ ≤ dist (a • UpperHalfPlane.I) (b • UpperHalfPlane.I) := by
  have hc : a⁻¹ * b ≠ 1 := by
    intro h
    exact hne (inv_mul_eq_one.mp h)
  have h := hthick (a⁻¹ * b) (Γ.mul_mem (Γ.inv_mem ha) hb) hc
  rw [← (isometry_smul ℍ a).dist_eq] at h
  simpa only [mul_smul, smul_inv_smul] using h

/-- Uniform cardinal bound for the complete R-window in the thick case.
The constant depends only on R and δ, never on Γ. -/
theorem thick_window_uniform_bound (R δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ Γ : Subgroup G,
      (∀ a ∈ Γ, a ≠ 1 → 2 * δ ≤ dist UpperHalfPlane.I (a • UpperHalfPlane.I)) →
      {a : G | a ∈ Γ ∧ dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ R}.Finite ∧
      {a : G | a ∈ Γ ∧ dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ R}.ncard ≤ M := by
  classical
  obtain ⟨M, hM⟩ := totallyBounded_uniform_card_bound
    (closedBall UpperHalfPlane.I R) (isCompact_closedBall _ _).totallyBounded δ hδ
  refine ⟨M, ?_⟩
  intro Γ hthick
  let W : Set G := {a | a ∈ Γ ∧ dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ R}
  let f : G → ℍ := fun a => a • UpperHalfPlane.I
  have hpair : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → 2 * δ ≤ dist (f a) (f b) := by
    intro a ha b hb hne
    exact orbit_separated_of_thick Γ δ hthick ha.1 hb.1 hne
  have hinj : InjOn f W := by
    intro a ha b hb heq
    by_contra hne
    have h := hpair a ha b hb hne
    rw [heq, dist_self] at h
    linarith
  have hsub : f '' W ⊆ closedBall UpperHalfPlane.I R := by
    rintro _ ⟨a, ha, rfl⟩
    simpa only [mem_closedBall, f, dist_comm] using ha.2
  have hsep : (f '' W).Pairwise (fun x y => 2 * δ ≤ dist x y) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact hpair a ha b hb (fun h => hne (congrArg f h))
  obtain ⟨hfin, hbound⟩ := hM (f '' W) hsub hsep
  have hW : W.Finite := hfin.of_finite_image hinj
  refine ⟨hW, ?_⟩
  change W.ncard ≤ M
  rwa [← hinj.ncard_image]

/-- The same subgroup-independent bound applies to the paper's original primitives. -/
theorem thick_primitiveWindow_uniform_bound (R δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ Γ : Subgroup G,
      (∀ a ∈ Γ, a ≠ 1 → 2 * δ ≤ dist UpperHalfPlane.I (a • UpperHalfPlane.I)) →
      (primitiveWindow Γ R).Finite ∧ (primitiveWindow Γ R).ncard ≤ M := by
  obtain ⟨M, hM⟩ := thick_window_uniform_bound R δ hδ
  refine ⟨M, ?_⟩
  intro Γ hthick
  obtain ⟨hfin, hbound⟩ := hM Γ hthick
  have hsub : primitiveWindow Γ R ⊆
      {a : G | a ∈ Γ ∧ dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ R} :=
    fun _ ha => ⟨ha.1.1, ha.2⟩
  exact ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans hbound⟩

end WP.V5.RootedHolonomy
