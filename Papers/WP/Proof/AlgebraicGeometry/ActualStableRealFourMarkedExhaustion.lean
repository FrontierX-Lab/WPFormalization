import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedMass

/-! Concentration of the normalized weights on the first chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale Pieces
variable {i j : Index copies} {x y : Model 1}


local notation "ι₀" => label 0
variable (R : system.Pairs)

theorem widths : Tendsto (fun n => 2 * width n) atTop (𝓝 0) := by
  have ht : Tendsto spanR atTop atTop := radius_top.comp (tendsto_add_atTop_nat 7)
  simpa [width] using (ht.inv_tendsto_atTop.const_mul 2).const_mul 2

theorem cap_mass_eventually (hx : x ∈ locus) (hn : x ≠ 0) (k : Fin 3) (hk : k ≠ 0) :
    ∀ᶠ n in atTop, mass R (cap k n) ι₀ x = 0 := by
  have hx₀ : x 0 ≠ 0 := by
    have h := norm_pos_iff.mpr hn
    rw [model_norm] at h
    exact norm_pos_iff.mp h
  let u : ℂ := ![x 0, (x 0)⁻¹, 1 - x 0] k
  have hu : u ≠ 0 := by
    unfold u
    fin_cases k
    · exact hx₀
    · exact inv_ne_zero hx₀
    · exact sub_ne_zero.mpr (Ne.symm (show x 0 ≠ 1 from hx))
  filter_upwards [widths.eventually (gt_mem_nhds (norm_pos_iff.mpr hu))] with n h
  rw [mass_sheets R _ (show x ∈ (system ι₀).coordinates.domain from hx)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro a
  have e : u = a.1.val 0 := move_value k hk hx ((cap k n).inside a.1.property) a.2
  have he : a.1.val ∈ Metric.closedBall (0 : Model 1) (2 * width n) := a.1.property
  rw [Metric.mem_closedBall,dist_zero_right,model_norm,← e] at he
  exact False.elim (h.not_ge he)

theorem main_eventually (hx : x ∈ locus) (hn : x ≠ 0) :
    ∀ᶠ n in atTop, ((cover n).normalized R 0).weight x = 1 := by
  filter_upwards [(tendsto_add_atTop_nat 7).eventually (plateau hx),
    cap_mass_eventually R hx hn 1 (by decide),cap_mass_eventually R hx hn 2 (by decide)]
    with n h h₁ h₂
  have hp : (island (n+7)).weight x ≠ 0 := h.trans_ne (radius_pos _).ne'
  change (island (n+7)).weight x / (cover n).total R ι₀ x = 1
  rw [FiniteCover.total,Fin.sum_univ_three]
  change (island (n+7)).weight x / (mass R (island (n+7)) ι₀ x +
    mass R (cap 1 n) ι₀ x + mass R (cap 2 n) ι₀ x) = 1
  rw [h₁,h₂,add_zero,add_zero]
  have hm : mass R (island (n+7)) ι₀ x = (island (n+7)).weight x :=
    unique_mass R (island (n+7)) hx hp
  rw [hm,div_self hp]

theorem side_eventually (k : Fin 3) (hk : k ≠ 0) (hn : x ≠ 0) :
    ∀ᶠ n in atTop, ((cover n).normalized R k).weight x = 0 := by
  filter_upwards [widths.eventually (gt_mem_nhds (norm_pos_iff.mpr hn))] with n h
  by_contra e
  have he := ((cover n).normalized R k).supported x e
  have hb : x ∈ Metric.closedBall (0 : Model 1) (2 * width n) := by
    fin_cases k
    · exact False.elim (hk rfl)
    · exact he
    · exact he
  rw [Metric.mem_closedBall,dist_zero_right] at hb
  exact h.not_ge hb

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
