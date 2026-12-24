import Papers.WP.Proof.Local.TightPowerAnnulus
import Papers.WP.Proof.Local.TightFillingCover
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Pull a repeated point on the cyclic cover back through the developing map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups
open Set
namespace WP.V5.GenuineChildCut.TightFill
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Stage1 WP.V5.Stage1.CoherentLift

variable {Λ Δ : SurfaceGroup}

theorem cylinder (d : Deck Δ) (k : ℕ) (hk : 2 ≤ k)
    (ha : IsAxial ((d ^ k : Deck Δ) : PSL2))
    (f : C(unitInterval, ℍ)) (hf : f 1 = ((d ^ k : Deck Δ) : PSL2) • f 0) :
    ∃ s ∈ Ico (0 : unitInterval) 1, ∃ t ∈ Ico (0 : unitInterval) 1, s ≠ t ∧
      ∃ j : ℤ, ((d ^ j : Deck Δ) : PSL2) • f s = f t := by
  let l := classicalLift (Deck Δ) Δ.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Δ) Δ.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Δ) Δ.property.2
  let a := l.equivalence.symm d
  have he : l.equivalence a = d := l.equivalence.apply_symm_apply d
  have hk' : l.equivalence (a ^ k) = d ^ k := by rw [map_pow, he]
  have hr : ((d ^ k : Deck Δ) : PSL2) =
      (QuotientGroup.mk ((a : SL(2, ℝ)) ^ k) : PSL2) := by
    rw [← hk', ← l.projects (a ^ k)]
    rfl
  rw [hr] at ha
  have ht := (isAxial_mk_iff _).mp ha
  rw [← hk', CoherentLift.lift_action, Subgroup.coe_pow] at hf
  obtain ⟨s, hs, t, hT, hst, j, hj⟩ := annulus l.group a k hk f hf ht
  refine ⟨s, hs, t, hT, hst, j, ?_⟩
  rw [← he, ← map_zpow, CoherentLift.lift_action, Subgroup.coe_zpow]
  exact hj

theorem cylinder_hit (M : Cover Λ Δ) (d : Deck Δ) (k : ℕ) (hk : 2 ≤ k)
    (ha : IsAxial ((d ^ k : Deck Δ) : PSL2))
    (f : ℝ → ℍ) (hc : Continuous f) (L : ℝ) (hL : 0 < L)
    (hf : M.develop (f L) = ((d ^ k : Deck Δ) : PSL2) • M.develop (f 0)) :
    ∃ s ∈ Ico 0 L, ∃ t ∈ Ico 0 L, s ≠ t ∧
      ∃ (j : ℤ) (u : Deck Λ), M.deck u = d ^ j ∧ (u : PSL2) • f s = f t := by
  let g : C(unitInterval, ℍ) :=
    ⟨fun t => f (t.val * L), hc.comp (continuous_subtype_val.mul continuous_const)⟩
  have h : M.develop (g 1) = ((d ^ k : Deck Δ) : PSL2) • M.develop (g 0) := by
    change M.develop (f (1 * L)) = ((d ^ k : Deck Δ) : PSL2) • M.develop (f (0 * L))
    rwa [one_mul, zero_mul]
  obtain ⟨s, hs, t, ht, hn, j, hj⟩ := cylinder d k hk ha (M.develop.comp g) h
  have mem {r : unitInterval} (hr : r ∈ Ico 0 1) : r.val * L ∈ Ico 0 L :=
    ⟨mul_nonneg r.property.1 hL.le, mul_lt_of_lt_one_left hL hr.2⟩
  obtain ⟨a,ha'⟩ := M.onto (d ^ j)
  have he : M.develop ((a : PSL2) • g s) = M.develop (g t) := by
    rw [M.equivariant, ha']
    exact hj
  obtain ⟨b,hb,hb'⟩ := M.fibre _ _ he
  refine ⟨_, mem hs, _, mem ht, fun h => hn (Subtype.ext (mul_right_cancel₀ hL.ne' h)),
    j, b * a, ?_, ?_⟩
  · rw [map_mul, hb, one_mul, ha']
  rw [Subgroup.coe_mul, mul_smul]
  exact hb'

end WP.V5.GenuineChildCut.TightFill
