import Papers.WP.Proof.Local.TightReturnFrame

/-! Choose the direction and the initial point of the wall parameter. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut.TightReturn
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel Axial Axial.Classification WP.Geometry.HyperbolicCollar
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.CoherentLift
open WP.V5.BoundaryRelabelProposal ConvexDomain

variable {Γ : SurfaceGroup} (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ]
local notation "π₀" => OrbitSurface.projection l.group

include l in
theorem along (v : PSLAxis Γ) (u : ℝ → ℍ) (hu : Isometry u)
    (h : range u = range v.axis) :
    ∃ p : Deck Γ, (p = v.deck ∨ p = v.deck⁻¹) ∧
      ∀ t, (p : PSL2) • u t = u (t + v.period) := by
  let d := l.equivalence.symm v.deck
  have hp (t) : (d : SL(2, ℝ)) • u t ∈ range u := by
    obtain ⟨s,hs⟩ := h.subset (mem_range_self t)
    rw [h, read, ← hs, v.translates]
    exact mem_range_self _
  obtain ⟨r,hr⟩ := shift_of_line_preserved l.group u hu d hp
  have hd (t) : (v.deck : PSL2) • u t = u (t+r) := (read l _ _).symm.trans (hr t)
  have he : |r| = v.period := by
    obtain ⟨s,hs⟩ := h.subset (mem_range_self 0)
    have hh := congrArg (fun z => dist (u 0) z) (hd 0)
    rw [hu.dist_eq, Real.dist_eq, zero_add, zero_sub, abs_neg, ← hs, v.translates,
      v.isometry.dist_eq, Real.dist_eq, sub_add_cancel_left, abs_neg,
      abs_of_pos v.period_pos] at hh
    exact hh.symm
  rcases le_total 0 r with h'|h'
  · rw [abs_of_nonneg h'] at he
    exact ⟨_,Or.inl rfl,he ▸ hd⟩
  rw [abs_of_nonpos h'] at he
  refine ⟨v.deck⁻¹, Or.inr rfl, fun t => ?_⟩
  change (v.deck : PSL2)⁻¹ • u t = _
  rw [inv_smul_eq_iff, hd, ← he, neg_add_cancel_right]

omit [IsCancelSMul l.group ℍ] in
theorem simple_shift (v : ActualSimpleOriginalCurve Γ) (u : ℝ → ℍ) (hu : Isometry u)
    (h : range u = range v.val.axis) :
    InjOn ((π₀) ∘ u) (Ico 0 v.val.period) := by
  intro s hs t ht he
  obtain ⟨x,hx⟩ := h.subset (mem_range_self s)
  obtain ⟨y,hy⟩ := h.subset (mem_range_self t)
  have hd : |x-y| = |s-t| := by
    rw [← Real.dist_eq, ← Real.dist_eq, ← v.val.isometry.dist_eq, hx, hy, hu.dist_eq]
  have hm : |x-y| < v.val.period := hd ▸ abs_lt.mpr
    ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff l.group _ _).mp he
  have hx' : x ∈ Ico (min x y) (min x y + v.val.period) :=
    ⟨min_le_left _ _,by rw [← min_add_add_right, lt_min_iff]; constructor <;>
      linarith [v.val.period_pos, le_abs_self (x-y)]⟩
  have hy' : y ∈ Ico (min x y) (min x y + v.val.period) :=
    ⟨min_le_right _ _,by rw [← min_add_add_right, lt_min_iff]; constructor <;>
      linarith [v.val.period_pos, neg_le_abs (x-y)]⟩
  apply hu.injective
  rw [← hx, ← hy]
  apply congrArg v.val.axis
  apply CuspSecant.injective v (min x y) hx' hy'
  exact (projection_eq_iff Γ _ _).mpr ⟨l.equivalence g, by
    rw [hx,hy]
    exact (lift_action _ l g _).trans hg⟩

end WP.V5.GenuineChildCut.TightReturn
end
