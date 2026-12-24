import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLogPlateau

/-! Flatten the metric where all local branches meet the plateau. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

open Moving.FibreIntegral.Relative

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {i j : Index Y} {x y : Model d}
    [∀ i, LocallyOfFiniteType (Y i).ground] {l : Fin n}
    (m : Hermitian.Metric (line R l)) (u : Cutoff P)

namespace LogCorrection

def FlatNear (i : Index Y) (x : Model d) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ z : ℂ, ∀ a : ℂ → Model d, AnalyticAt ℂ a z → a z = y →
    LogFrame (fun w => Real.log (m.normSq i (a w))) z

theorem FlatNear.congr {m m' : Hermitian.Metric (line R l)}
    (h : FlatNear m i x) (he : m'.normSq i =ᶠ[𝓝 x] m.normSq i) : FlatNear m' i x := by
  filter_upwards [h,he.eventuallyEq_nhds] with y hy he'
  intro z a ha hz
  refine (hy z a ha hz).congr ?_
  subst y
  filter_upwards [ha.continuousAt.eventually he'] with w hw
  exact congrArg Real.log hw

local notation "A" => Fibre R i u.target x u.support

theorem plateau_flat (hx : x ∈ (P i).coordinates.domain) (c : ℝ)
    (hb : ∀ a : (A), ∀ᶠ w in 𝓝 a.val.1, u.weight w = 1) (hc : c * mass R u i x = 1) :
    FlatNear (corrected m u c) i x := by
  let _ := fibre_finite R hx u.compact u.inside
  let _ := Fintype.ofFinite (A)
  let F (a : (A)) (w : Model d) := factor R i u.target l (branch hx u.inside a w).2
  have hv (a : (A)) : AnalyticAt ℂ (F a) x := factor_branch R hx u.inside a l
  have hn (a : (A)) (w : Model d) : F a w ≠ 0 := factor_nonzero _ _ _ _ _
  have he : ∀ᶠ w in 𝓝 x, Real.log ((corrected m u c).normSq i w) =
      ∑ a : (A), c * Real.log (Complex.normSq (F a w)) := by
    have hc' : c * (Fintype.card (A) : ℝ) = 1 := (plateau_mass u hb) ▸ hc
    filter_upwards [plateau m u hx hb,(P i).coordinates.isOpen.eventually_mem hx] with w hw hw'
    rw [log_corrected m u c hw',hw,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_sub,← mul_assoc,hc',one_mul,← Finset.mul_sum]
    exact sub_sub_cancel _ _
  have ha : ∀ᶠ w in 𝓝 x, ∀ a : (A), AnalyticAt ℂ (F a) w :=
    eventually_all.mpr fun a => (hv a).eventually_analyticAt
  filter_upwards [he.eventually_nhds,ha] with y hy hy'
  intro z a hf hz
  subst y
  apply LogFrame.weighted (fun _ : (A) => c) (fun r w => Real.log (Complex.normSq (F r (a w))))
  · intro r
    exact LogFrame.of_unit ((hy' r).comp hf) (hn r _) (Eventually.of_forall fun _ => rfl)
  exact hf.continuousAt.eventually hy

theorem untouched (hx : x ∈ (P i).coordinates.domain) (c : ℝ) (h : FlatNear m i x)
    (hn : ∀ _ : (A), False) : FlatNear (corrected m u c) i x := by
  let _ : IsEmpty (A) := ⟨hn⟩
  let _ : Fintype (A) := Fintype.ofIsEmpty
  apply h.congr
  filter_upwards [plateau m u hx (fun a => (hn a).elim)] with w hw
  simp only [Finset.univ_eq_empty,Finset.sum_empty] at hw
  simp [corrected,hw]

end LogCorrection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
