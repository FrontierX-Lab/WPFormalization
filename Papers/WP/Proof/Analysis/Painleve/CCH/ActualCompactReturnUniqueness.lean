import Papers.WP.Proof.Analysis.Painleve.CCH.ActualInverseClockBootstrap

/-! Actual lifts of the same noncritical coordinate path have unique physical points. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveOriginalClockBridge
open Complex Set Filter Metric MeasureTheory
open PainleveClockBootstrap PainleveAngularReturn PainleveBulkAdiabatic PainleveCompactReturn
open PainlevePositivePrefix PainleveNativeActual PainleveNativeEnergy PainleveBorel
open scoped _root_.Topology

/-- Connected lift uniqueness uses actual local analytic inverses, not a model ODE. -/
lemma analytic_noncritical_lift_unique {ι : Type*} [TopologicalSpace ι] [PreconnectedSpace ι]
    (F : ℂ → ℂ) (X Y : ι → ℂ) (hX : Continuous X) (hY : Continuous Y)
    (hAnalytic : ∀ t, AnalyticAt ℂ F (X t)) (hDeriv : ∀ t, deriv F (X t) ≠ 0)
    (hComp : ∀ t, F (X t) = F (Y t)) (t₀ : ι) (h₀ : X t₀ = Y t₀) : X = Y := by
  let A : Set ι := {t | X t = Y t}
  have hClosed : IsClosed A := isClosed_eq hX hY
  have hOpen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have he : X t = Y t := ht
    have hInv := (hAnalytic t).hasStrictDerivAt.eventually_left_inverse (hDeriv t)
    have hXt := hX.continuousAt.eventually hInv
    have hYt : Tendsto Y (𝓝 t) (𝓝 (X t)) := by
      simpa only [ContinuousAt, he] using (hY.continuousAt (x := t))
    have hYv := hYt.eventually hInv
    filter_upwards [hXt, hYv] with u hu hv
    exact hu.symm.trans ((congrArg
      ((hAnalytic t).hasStrictDerivAt.localInverse F (deriv F (X t)) (X t) (hDeriv t))
      (hComp u)).trans hv)
  have hAll : A = univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨t₀, h₀⟩
  funext t
  have ht : t ∈ A := by rw [hAll]; exact mem_univ t
  exact ht

/-- The actual image path is literally the same positivePieceCoordinate i t. -/
lemma actual_compact_piece_physical_unique {a M d N : ℝ} (ha : 0 < a) {i : Fin 7}
    {s x : ℂ} {b c : PrefixState} {f g : PrefixSpace}
    (hf : IsActualCompactPiece a M i s x b f)
    (hg : IsActualCompactPiece d N i s x c g)
    (hStart : prefixCurveX x f 0 = prefixCurveX x g 0) :
    EqOn (prefixCurveX x f) (prefixCurveX x g) (Icc (0 : ℝ) 1) := by
  let X : PrefixTime → ℂ := fun t => prefixCurveX x f t
  let Y : PrefixTime → ℂ := fun t => prefixCurveX x g t
  have hAt (t : PrefixTime) := hf.2.2.2 t t.property
  have hBt (t : PrefixTime) := hg.2.2.2 t t.property
  have hEq : X = Y := analytic_noncritical_lift_unique (actualNativeSolution .upper) X Y
    ((prefixCurveX_continuous x f).comp continuous_subtype_val)
    ((prefixCurveX_continuous x g).comp continuous_subtype_val)
    (fun t => (hAt t).1) (fun t => by
      rw [(hAt t).2.2.1]
      exact norm_pos_iff.mp ((half_pos ha).trans_le (hAt t).2.2.2.2.1))
    (fun t => (hAt t).2.1.trans (hBt t).2.1.symm) ⟨0, by norm_num⟩ hStart
  intro t ht
  exact congrFun hEq ⟨t, ht⟩

/-- At nonzero reference x, actual energy also identifies the normalized state coordinate. -/
lemma actual_compact_piece_unique {a M d N : ℝ} (ha : 0 < a) {i : Fin 7}
    {s x : ℂ} (hx : x ≠ 0) {b c : PrefixState} {f g : PrefixSpace}
    (hf : IsActualCompactPiece a M i s x b f)
    (hg : IsActualCompactPiece d N i s x c g)
    (hStart : prefixCurveX x f 0 = prefixCurveX x g 0) : f = g := by
  have hEq := actual_compact_piece_physical_unique ha hf hg hStart
  apply BoundedContinuousFunction.ext
  intro t
  have hXt := hEq t.property
  have hAt := hf.2.2.2 t t.property
  have hBt := hg.2.2.2 t t.property
  have hSt : prefixCurveS s x f t = prefixCurveS s x g t := by
    rw [← hAt.2.2.2.1, ← hBt.2.2.2.1, hXt]
  rw [prefixCurveX, prefixCurveX, prefixCurveState_at f t.property,
    prefixCurveState_at g t.property] at hXt
  rw [prefixCurveS, prefixCurveS, prefixCurveState_at f t.property,
    prefixCurveState_at g t.property] at hSt
  funext j
  fin_cases j
  · exact add_left_cancel hXt
  · exact (div_left_inj' hx).mp (add_left_cancel hSt)

/-- Both cycles use the same seven image paths and the same six joins. -/
theorem actual_compact_cycle_physical_unique {a M d N : ℝ} (ha : 0 < a)
    {s x : ℂ} {f g : Fin 7 → PrefixSpace}
    (hf : IsActualCompactCycle a M s x f) (hg : IsActualCompactCycle d N s x g) :
    ∀ i, EqOn (prefixCurveX x (f i)) (prefixCurveX x (g i)) (Icc (0 : ℝ) 1) := by
  intro i
  induction i using Fin.induction with
  | zero =>
    exact actual_compact_piece_physical_unique ha (hf.2.2 0).2 (hg.2.2 0).2
      ((compact_cycle_base hf).1.trans (compact_cycle_base hg).1.symm)
  | succ i ih =>
    exact actual_compact_piece_physical_unique ha (hf.2.2 i.succ).2 (hg.2.2 i.succ).2
      ((compact_cycle_join hf i).1.symm.trans
        ((ih (by norm_num : (1 : ℝ) ∈ Icc 0 1)).trans (compact_cycle_join hg i).1))

/-- Seven-piece uniqueness includes all six joins and every physical point, independently of
which compact supplier or Banach witness produced either cycle. -/
theorem actual_compact_cycle_unique {a M d N : ℝ} (ha : 0 < a)
    {s x : ℂ} (hx : x ≠ 0) {f g : Fin 7 → PrefixSpace}
    (hf : IsActualCompactCycle a M s x f) (hg : IsActualCompactCycle d N s x g) : f = g := by
  have hPiece (i : Fin 7) (hZero : f i ⟨0, by norm_num⟩ = g i ⟨0, by norm_num⟩) :
      f i = g i := by
    apply actual_compact_piece_unique ha hx (hf.2.2 i).2 (hg.2.2 i).2
    simp only [prefixCurveX, prefixCurveState_at _ (by norm_num : (0 : ℝ) ∈ Icc 0 1), hZero]
  funext i
  induction i using Fin.induction with
  | zero => exact hPiece 0 (hf.1.trans hg.1.symm)
  | succ i ih =>
    exact hPiece i.succ ((hf.2.1 i).trans
      ((congrArg (fun p : PrefixSpace => p ⟨1, by norm_num⟩) ih).trans (hg.2.1 i).symm))

/-- Any two certified actual returns from the same physical initial point coincide. -/
theorem actual_compact_step_endpoint_unique {C D : ℝ} {x y z : ℂ}
    (hxy : ActualCompactStep C x y) (hxz : ActualCompactStep D x z) : y = z := by
  obtain ⟨a, M, f, ha, _hM, hf, rfl⟩ := hxy.cycle
  obtain ⟨d, N, g, _hd, _hN, hg, rfl⟩ := hxz.cycle
  exact actual_compact_cycle_physical_unique ha hf hg 6 (by norm_num)

end WP.Analysis.PainleveOriginalClockBridge
