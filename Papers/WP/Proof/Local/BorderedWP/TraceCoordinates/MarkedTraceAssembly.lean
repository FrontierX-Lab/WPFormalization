import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.MarkedPeripheralSign

/-! The frozen trace conclusion on a genuinely presented reference deck. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial

local notation "q" => QuotientGroup.mk' (Subgroup.center SL(2,ℝ))

private theorem exists_trace_two_cusp_lift (g : PSL2) (hg : IsParabolicPSL g) :
    ∃ A : SL(2,ℝ), q A = g ∧ Matrix.trace A.val = 2 := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective g
  have hT := parabolic_abs_trace A (hA.symm ▸ hg)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hT with h | h
  · exact ⟨A,hA,h⟩
  · refine ⟨-A,(projective_class_neg_eq A).trans hA,?_⟩
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg,h]
    norm_num

theorem exists_trace_two_labelled_lift {Γ : SurfaceGroup} {n : ℕ} (P : PeripheralSystem Γ n)
    (i : Fin n) (b : Deck Γ)
    (hb : ∃ d : Deck Γ,
      b = d * P.generator i * d⁻¹ ∨ b = d * (P.generator i)⁻¹ * d⁻¹) :
    ∃ A : SL(2,ℝ), q A = (b : PSL2) ∧ Matrix.trace A.val = 2 := by
  obtain ⟨D,hD⟩ := exists_trace_two_cusp_lift (P.generator i : PSL2) (P.parabolic i)
  obtain ⟨k,hk⟩ := hb
  obtain ⟨K,hK⟩ := QuotientGroup.mk_surjective (k : PSL2)
  change q K = (k : PSL2) at hK
  rcases hk with h | h
  · refine ⟨K * D * K⁻¹, ?_, ?_⟩
    · rw [map_mul,map_mul,map_inv,hK,hD.1,h]
      rfl
    · exact (trace_conjugate D K).trans hD.2
  · refine ⟨K * D⁻¹ * K⁻¹, ?_, ?_⟩
    · rw [map_mul,map_mul,map_inv,map_inv,hK,hD.1,h]
      rfl
    · rw [trace_conjugate,Uniqueness.trace_inv,hD.2]

private theorem labelled_cusp_ne_one {Γ : SurfaceGroup} {n : ℕ} (P : PeripheralSystem Γ n)
    (i : Fin n) (b : Deck Γ)
    (hb : ∃ d : Deck Γ,
      b = d * P.generator i * d⁻¹ ∨ b = d * (P.generator i)⁻¹ * d⁻¹) : b ≠ 1 := by
  obtain ⟨d,hd⟩ := hb
  intro h
  rcases hd with he | he
  · exact (P.primitive i).1 ((MulAut.conj d).injective (he.symm.trans (h.trans (map_one _).symm)))
  · have h' : (P.generator i)⁻¹ = 1 :=
      (MulAut.conj d).injective (he.symm.trans (h.trans (map_one _).symm))
    exact (P.primitive i).1 (inv_eq_one.mp h')

/-- The signed lifts use the same given ordered peripheral words. -/
theorem marked_trace_lifts_of_reference_peripheral_triple
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (L : Fin 3 → ℝ)
    (rho : MarkedRepresentation P L) (b : Fin 3 → Deck R.val)
    (hprod : b 0 * b 1 * b 2 = 1)
    (hLabel : ∀ i, ∃ d : Deck R.val,
      b i = d * P.generator i * d⁻¹ ∨ b i = d * (P.generator i)⁻¹ * d⁻¹)
    (hNon : ¬Commute (b 0) (b 1)) :
    ∃ lift : Fin 3 → SL(2,ℝ),
      (∀ j : Fin 3, (QuotientGroup.mk (lift j) : PSL2) = rho.val.hom (b j)) ∧
      lift 0 * lift 1 * lift 2 = 1 ∧
      Matrix.trace (lift 0).val = 2 * Real.cosh (L 0 / 2) ∧
      Matrix.trace (lift 1).val = 2 * Real.cosh (L 1 / 2) ∧
      Matrix.trace (lift 2).val = -(2 * Real.cosh (L 2 / 2)) := by
  choose X hX hXt using fun i => exists_trace_two_labelled_lift P i (b i) (hLabel i)
  choose Y hY hYt using fun i => exists_positive_peripheral_lift rho i (b i) (hLabel i)
  change ∀ i, q (Y i) = rho.val.hom (b i) at hY
  have hN (i : Fin 3) : b i ≠ 1 := labelled_cusp_ne_one P i (b i) (hLabel i)
  have hNX (i : Fin 3) : X i ≠ 1 := by
    intro h
    apply hN i
    have he := hX i
    rw [h,map_one] at he
    exact Subtype.ext he.symm
  have hNY (i : Fin 3) : Y i ≠ 1 := by
    intro h
    apply hN i
    apply rho.property.faithful
    have he := hY i
    rw [h,map_one] at he
    exact he.symm.trans (map_one _).symm
  have htY (i : Fin 3) : 2 ≤ Matrix.trace (Y i).val := by
    rw [hYt]
    linarith [Real.one_le_cosh (L i / 2)]
  let Γ := Deck R.val
  let Δ := rho.val.hom.range
  letI : DiscreteTopology Γ := R.val.property.1
  letI : DiscreteTopology Δ := rho.property.discrete
  have hΓ (i : Fin 3) : q (X i) ∈ Γ := hX i ▸ (b i).property
  have hΔ (i : Fin 3) : q (Y i) ∈ Δ := ⟨b i,(hY i).symm⟩
  have hP : q (X 0) * q (X 1) * q (X 2) = 1 := by
    rw [hX,hX,hX,← Subgroup.coe_mul,← Subgroup.coe_mul,hprod]
    rfl
  have hP' : q (Y 0) * q (Y 1) * q (Y 2) = 1 := by
    rw [hY,hY,hY, ← map_mul, ← map_mul,hprod,map_one]
  have hXn : ¬Commute (q (X 0)) (q (X 1)) := by
    rw [hX,hX]
    intro h
    exact hNon (Subtype.ext h.eq)
  have hYn : ¬Commute (q (Y 0)) (q (Y 1)) := by
    rw [hY,hY]
    intro h
    apply hNon
    change b 0 * b 1 = b 1 * b 0
    apply rho.property.faithful
    simpa only [map_mul] using h.eq
  obtain ⟨e,_,he⟩ := rho.property.marking
  have hNeg := marked_peripheral_product_trace_negative Γ Δ X Y hΓ hΔ hXt htY hNX hNY hP hP'
    hXn hYn e (fun i z => by rw [hX,hY]; exact he (b i) z)
  obtain ⟨lift,hL,hABC,hA,hB,hC⟩ := exists_peripheral_lift_triple rho b hprod hLabel
    (Y 0) (Y 1) (hY 0) (hY 1) (hYt 0) (hYt 1) hNeg
  exact ⟨lift,hL,hABC,hA,hB,hC⟩

/-- On a true reference peripheral presentation, the representation fixes
the exact SL trace pattern for every nonnegative cuff-length tuple. -/
theorem marked_trace_of_reference_peripheral_triple
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (L : Fin 3 → ℝ)
    (rho : MarkedRepresentation P L) (b : Fin 3 → Deck R.val)
    (hGen : Subgroup.closure {b 0,b 1} = ⊤)
    (hprod : b 0 * b 1 * b 2 = 1)
    (hLabel : ∀ i, ∃ d : Deck R.val,
      b i = d * P.generator i * d⁻¹ ∨ b i = d * (P.generator i)⁻¹ * d⁻¹)
    (hNon : ¬Commute (b 0) (b 1)) :
    ∃ (a : Fin 3 → Deck R.val) (lift : Fin 3 → SL(2,ℝ)),
      Subgroup.closure {a 0,a 1} = ⊤ ∧ a 0*a 1*a 2=1 ∧
      (∀ j : Fin 3, ∃ d : Deck R.val,
        a j=d*P.generator j*d⁻¹ ∨ a j=d*(P.generator j)⁻¹*d⁻¹) ∧
      (∀ j : Fin 3, (QuotientGroup.mk (lift j) : PSL2)=rho.val.hom (a j)) ∧
      lift 0*lift 1*lift 2=1 ∧
      Matrix.trace (lift 0).val=2*Real.cosh (L 0/2) ∧
      Matrix.trace (lift 1).val=2*Real.cosh (L 1/2) ∧
      Matrix.trace (lift 2).val=-(2*Real.cosh (L 2/2)) := by
  obtain ⟨lift,hL,hABC,hA,hB,hC⟩ :=
    marked_trace_lifts_of_reference_peripheral_triple R P L rho b hprod hLabel hNon
  exact ⟨b,lift,hGen,hprod,hLabel,hL,hABC,hA,hB,hC⟩

#print axioms marked_trace_of_reference_peripheral_triple

end WP.V5.Local.BorderedWP.TraceCoordinates
