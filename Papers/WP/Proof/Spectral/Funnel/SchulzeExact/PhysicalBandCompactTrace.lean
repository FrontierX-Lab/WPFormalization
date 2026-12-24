import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalCompactNuclearDiagonal
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.RectangularTraceKernelReadout

/-! The signed two-point end comparison comes from two crossed band
factorizations on the same measured period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal

namespace WP.V5.Spectral.SchulzeExact

set_option maxHeartbeats 1350000 in
-- The signed series crosses two different Hilbert bases before taking its diagonal.
/-- The original signed compact-cell kernel provides the difference of the
traces of its two factorizations on the whole physical period. -/
theorem physical_band_signed_diagonal_of_compact_supported_cells
    {X E I J : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Countable I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (e : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ (Lp ℂ 2 μ))
    (K L : Bool → E →L[ℂ] Lp ℂ 2 μ) (M : Bool → E →L[ℂ] E)
    (hK : ∀ r, Summable (fun j => ‖(K r).adjoint (b j)‖ ^ 2))
    (hL : ∀ r, Summable (fun j => ‖(L r).adjoint (b j)‖ ^ 2))
    (F : X → X → ℂ) (U : Set X) (hU : IsSigmaCompact U)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ U))
    (hOff : ∀ᵐ x ∂μ, x ∉ U → F x x = 0)
    (hKOff : ∀ r a, ∀ᵐ x ∂μ, x ∉ U → K r a x = 0) :
    let T (r : Bool) := (K r).comp ((M r).comp (L r).adjoint)
    (∀ (D₀ : Set X), IsCompact D₀ → D₀ ⊆ U →
      ∀ (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ∞), s ⊆ D₀ → 0 < μ s →
      let u := physicalNormalizedCell μ hs hμs
      inner ℂ u ((T true - T false) u) = (μ.real s)⁻¹ •
        (∫ x in s, ∫ y in s, F x y ∂μ ∂μ)) →
    Integrable (fun x => F x x) μ ∧
      HasSum (fun j => inner ℂ (b j) ((T true - T false) (b j))) (∫ x, F x x ∂μ) := by
  intro T hCell
  let A (r : Bool) (i : I) := K r (M r (e i))
  let B (r : Bool) (i : I) := L r (e i)
  have hA (r : Bool) : Summable (fun i => ‖A r i‖ ^ 2) := by
    let C := (M r).adjoint.comp (K r).adjoint
    have hC : Summable (fun j => ‖C (b j)‖ ^ 2) := by
      refine ((hK r).mul_left (‖(M r).adjoint‖ ^ 2)).of_nonneg_of_le
        (fun _ => sq_nonneg _) fun j => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((M r).adjoint.le_opNorm ((K r).adjoint (b j))) _
    simpa only [A,C,adjoint_comp,adjoint_adjoint,comp_apply] using
      rectangular_adjoint_basis_square_summable b e C hC
  have hB (r : Bool) : Summable (fun i => ‖B r i‖ ^ 2) := by
    simpa only [B,adjoint_adjoint] using
      rectangular_adjoint_basis_square_summable b e (L r).adjoint (hL r)
  have hR (r : Bool) : HasSum (fun i => rankOne ℂ (A r i) (B r i)) (T r) := by
    have h := (physical_rectangular_end_rankOne_series e ((K r).comp (M r)) (L r)
      (hA r) (hB r)).2
    simpa only [A, B, T, comp_assoc, comp_apply] using h
  let a := Sum.elim (A true) (fun i => -(A false i))
  let v := Sum.elim (B true) (B false)
  have ha : Summable (fun i => ‖a i‖ ^ 2) :=
    Summable.sum _ (hA true) (by
      simpa only [a, Function.comp_def, Sum.elim_inr, norm_neg] using hA false)
  have hv : Summable (fun i => ‖v i‖ ^ 2) := Summable.sum _ (hB true) (hB false)
  have hNeg (i : I) :
      rankOne ℂ (-(A false i)) (B false i) = -(rankOne ℂ (A false i) (B false i)) := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [rankOne_apply, neg_apply, smul_neg]
  let q (i : I ⊕ I) := rankOne ℂ (a i) (v i)
  have hTrue : HasSum (q ∘ Sum.inl) (T true) := by
    simpa only [q,a,v,Function.comp_def,Sum.elim_inl] using hR true
  have hFalse : HasSum (q ∘ Sum.inr) (-(T false)) := by
    simpa only [q,a,v,Function.comp_def,Sum.elim_inr,hNeg] using (hR false).neg
  have hT : HasSum q (T true - T false) := by
    rw [sub_eq_add_neg]
    exact hTrue.sum hFalse
  have hSupp (i : I ⊕ I) : ∀ᵐ x ∂μ, x ∉ U → a i x = 0 := by
    cases i with
    | inl i => exact hKOff true (M true (e i))
    | inr i =>
      filter_upwards [hKOff false (M false (e i)),Lp.coeFn_neg (A false i)] with x hx hNeg hxU
      change (-A false i : Lp ℂ 2 μ) x = 0
      rw [hNeg,Pi.neg_apply,hx hxU,neg_zero]
  obtain ⟨D,hD,hDU⟩ := hU
  exact physical_nuclear_diagonal_of_compact_supported_cell_readouts μ b a v _ ha hv hT F U D hD
    (fun n => hDU ▸ subset_iUnion D n) (by rw [hDU]) hF hOff hSupp hCell

/-- A global signed cell readout also determines the whole-period band trace. -/
theorem physical_band_signed_diagonal_of_compact_cells
    {X E I J : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Countable I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (e : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ (Lp ℂ 2 μ))
    (K L : Bool → E →L[ℂ] Lp ℂ 2 μ) (M : Bool → E →L[ℂ] E)
    (hK : ∀ r, Summable (fun j => ‖(K r).adjoint (b j)‖ ^ 2))
    (hL : ∀ r, Summable (fun j => ‖(L r).adjoint (b j)‖ ^ 2))
    (F : X → X → ℂ) (U : Set X) (hU : IsSigmaCompact U)
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ U))
    (hOff : ∀ᵐ x ∂μ, x ∉ U → F x x = 0)
    (hKOff : ∀ r a, ∀ᵐ x ∂μ, x ∉ U → K r a x = 0) :
    let T (r : Bool) := (K r).comp ((M r).comp (L r).adjoint)
    (∀ (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ∞), s ⊆ U → 0 < μ s →
      let u := physicalNormalizedCell μ hs hμs
      inner ℂ u ((T true - T false) u) = (μ.real s)⁻¹ •
        (∫ x in s, ∫ y in s, F x y ∂μ ∂μ)) →
    Integrable (fun x => F x x) μ ∧
      HasSum (fun j => inner ℂ (b j) ((T true - T false) (b j))) (∫ x, F x x ∂μ) := by
  intro T hCell
  exact physical_band_signed_diagonal_of_compact_supported_cells μ e b K L M hK hL F U hU
    hF hOff hKOff (fun _ _ hDU s hs hμs hsD hPos => hCell s hs hμs (hsD.trans hDU) hPos)

end WP.V5.Spectral.SchulzeExact
