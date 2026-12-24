import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiWinding

/-! Unit winding propagates on connected families with locally varying periods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Set Metric Function
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale Pieces Physical
namespace Drop.Cycles

theorem drift_integer {f H : ℝ → ℂ} {k : ℕ} (he : ∀ a, Complex.exp (H a) = f a)
    (hp : Periodic f (k : ℝ)) : ∃ m : ℤ, drift H k = m := by
  have h : Complex.exp (H k) = Complex.exp (H 0) := by
    rw [he,he]
    simpa using hp 0
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨m-k,?_⟩
  rw [drift,hm,add_sub_cancel_left]
  simp

theorem drift_tiny {f H : ℝ → ℂ} {k : ℕ} (he : ∀ a, Complex.exp (H a) = f a)
    (hp : Periodic f (k : ℝ)) (h : |drift H k| < 1) : drift H k = 0 := by
  obtain ⟨m,hm⟩ := drift_integer he hp
  rw [hm] at h ⊢
  have h' : |m| < 1 := by exact_mod_cast h
  have := abs_lt.mp h'
  exact_mod_cast (show m = 0 by omega)

theorem unitWinding_continuation {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z]
    (f : Z → ℝ → ℂ) (hf : Continuous (uncurry f)) (hn : ∀ z a, f z a ≠ 0)
    (hp : ∀ z, ∃ k : ℕ, 0 < k ∧ ∀ᶠ y in 𝓝 z, Periodic (f y) (k : ℝ))
    (h₀ : ∃ z, UnitWinding (f z)) : ∀ z, UnitWinding (f z) := by
  have hl (z) : ∃ H : ℝ → ℂ, Continuous H ∧ ∀ a, Complex.exp (H a) = f z a := by
    obtain ⟨_,_,h⟩ := hp z
    obtain ⟨H,_,hc,he,_⟩ := periodic_log (hf.comp (f := fun a => (z,a))
      (continuous_const.prodMk continuous_id)) (hn z) h.self_of_nhds
    exact ⟨H,hc,he⟩
  choose H hc he using hl
  have h := continuous_increments H hc (by simp only [he]; exact hf)
  have hd (k : ℕ) : Continuous (fun z => drift (H z) k) :=
    ((Complex.continuous_im.comp (h.comp
      (continuous_id.prodMk (continuous_const (y := (k : ℝ)))))).div_const _).sub continuous_const
  let W := {z | UnitWinding (f z)}
  have hw : IsClopen W := by
    constructor
    swap
    · apply isOpen_iff_mem_nhds.mpr
      intro z hz
      obtain ⟨k,hk,hp'⟩ := hp z
      have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
      have hs := (unitWinding_iff (hc z) (he z) hk' hp'.self_of_nhds).mp hz
      have ht : |drift (H z) k| < 1 := by simp [hs]
      filter_upwards [hp',(hd k).abs.continuousAt.eventually (gt_mem_nhds ht)] with y hy hy'
      exact (unitWinding_iff (hc y) (he y) hk' hy).mpr (drift_tiny (he y) hy hy')
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨k,hk,hp'⟩ := hp z
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hs := mt (unitWinding_iff (hc z) (he z) hk' hp'.self_of_nhds).mpr hz
    filter_upwards [hp',(hd k).continuousAt.eventually_ne hs] with y hy hy'
    exact mt (unitWinding_iff (hc y) (he y) hk' hy).mp hy'
  intro z
  change z ∈ W
  rw [hw.eq_univ h₀]
  exact mem_univ z

end Drop.Cycles
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
