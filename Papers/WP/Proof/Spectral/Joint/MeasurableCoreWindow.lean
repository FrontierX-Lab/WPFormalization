import Papers.WP.Proof.Spectral.OperatorFormCore.ApproximateSpectrum

/-! Compact spectral windows can be tested using countably many residuals
on an arbitrary dense subset of the graph of a self-adjoint operator. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Joint.MeasurableCore
open Set Filter PartialSpectral WP.V5.Spectral.OperatorFormCore
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A common spectral point is obtained by compactness, with no assumption
that the intersection contains an eigenvalue. -/
theorem graph_window_iff (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (hc : A.IsClosed)
    (s : ℕ → E × E) (hs : closure (range s) = (A.graph : Set (E × E)))
    (I : Set ℝ) (hi : IsCompact I) (u : ℕ → I) (hu : DenseRange u) :
    (∃ x ∈ I, x ∈ realSpectrum A) ↔
      ∀ k : ℕ, ∃ d m : ℕ,
        ‖(s m).2 - ((u d).val : ℂ) • (s m).1‖ < (1 / ((k : ℝ) + 1)) * ‖(s m).1‖ := by
  constructor
  · rintro ⟨x, hx, hspec⟩ k
    let ε := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by unfold ε; positivity
    obtain ⟨v, hv, hsmall⟩ :=
      exists_unit_residual_lt_of_mem_realSpectrum A hA hc hspec hε
    have hopen : IsOpen {z : I | ‖A v - (z.val : ℂ) • (v : E)‖ < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    have hdu : Dense (range u) := hu
    obtain ⟨_, ⟨d, rfl⟩, hd⟩ :=
      hdu.exists_mem_open hopen ⟨⟨x, hx⟩, hsmall⟩
    let V := {p : E × E | ‖p.2 - ((u d).val : ℂ) • p.1‖ < ε * ‖p.1‖}
    have hV : IsOpen V := isOpen_lt (by fun_prop) (by fun_prop)
    have hm : ((v : E), A v) ∈ closure (range s) := by
      rw [hs]
      exact A.mem_graph v
    have hpt : ((v : E), A v) ∈ V := by
      change ‖A v - ((u d).val : ℂ) • (v : E)‖ < ε * ‖(v : E)‖
      rw [hv, mul_one]
      exact hd
    obtain ⟨_, hw, ⟨m, rfl⟩⟩ := mem_closure_iff.mp hm V hV hpt
    exact ⟨d, m, hw⟩
  · intro h
    choose d m hm using h
    let w : ℕ → ℝ := fun k => (u (d k)).val
    obtain ⟨x, hx, a, ha, hl⟩ :=
      hi.tendsto_subseq (x := w) (fun k => (u (d k)).property)
    refine ⟨x, hx, ?_⟩
    rintro ⟨R, _, hleft⟩
    have hNat : Tendsto (fun k : ℕ => (a k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ha.tendsto_atTop
    have heps : Tendsto (fun k => 1 / ((a k : ℝ) + 1)) atTop (𝓝 0) := by
      apply (tendsto_atTop_add_const_right atTop (1 : ℝ) hNat).inv_tendsto_atTop.congr'
      exact Eventually.of_forall fun k => (one_div ((a k : ℝ) + 1)).symm
    have hsmall : Tendsto (fun k => ‖R‖ * (1 / ((a k : ℝ) + 1) +
        |w (a k) - x|)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self, abs_zero, add_zero, mul_zero] using
        (heps.add (hl.sub_const x).abs).const_mul ‖R‖
    obtain ⟨k, hk⟩ := (hsmall.eventually_lt_const zero_lt_one).exists
    let p := s (m (a k))
    have hg : p ∈ A.graph := by
      change p ∈ (A.graph : Set (E × E))
      rw [← hs]
      exact subset_closure (mem_range_self _)
    obtain ⟨v, h₁, h₂⟩ := A.mem_graph_iff.mp hg
    have hR : ‖p.1‖ ≤ ‖R‖ * ‖p.2 - (x : ℂ) • p.1‖ := by
      rw [← h₁, ← h₂]
      simpa only [hleft] using R.le_opNorm (A v - (x : ℂ) • (v : E))
    have hn : ‖p.2 - (w (a k) : ℂ) • p.1‖ < 1 / ((a k : ℝ) + 1) * ‖p.1‖ := hm (a k)
    have hp : 0 < ‖p.1‖ := by
      by_contra! hle
      exact (not_lt_of_ge (norm_nonneg _))
        (hn.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle))
    have hb : ‖p.2 - (x : ℂ) • p.1‖ ≤ (1 / ((a k : ℝ) + 1) + |w (a k) - x|) * ‖p.1‖ := by
      rw [add_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((w (a k) : ℂ) • p.1) _).trans
        (add_le_add hn.le ?_)
      rw [← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hbad := hR.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg R))
    rw [← mul_assoc] at hbad
    exact (not_lt_of_ge hbad) ((mul_lt_mul_of_pos_right hk hp).trans_eq (one_mul _))

end WP.V5.Task2.CriticalMoving.Joint.MeasurableCore
