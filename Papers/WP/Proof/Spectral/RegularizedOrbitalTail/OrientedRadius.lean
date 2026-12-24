import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.OrientedCatalogue
import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.ActualCore

/-! The literal oriented count at each choice of the small Margulis radius. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

open scoped MatrixGroups UpperHalfPlane ENNReal BigOperators

namespace WP.V5.Stage1.OrbitalGaussian

open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.External.HyperbolicPacking WP.Geometry.ActualOrientedPrimitive

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- All originally oriented noncore repetitions at the given radius. -/
def actualOrientedNoncoreRepetitionsAt (d L : ℝ) : Finset (Primitive Γ × ℕ) := by
  classical
  exact ((actualOrientedShortPrimitives Γ hf L).product
    (Finset.range (Nat.ceil (max L 0 / (2*d))+1))).filter
      (fun p => 2*d ≤ length Γ p.1 ∧ ((p.2 : ℝ)+1)*length Γ p.1 ≤ L)

@[simp] theorem mem_actualOrientedNoncoreRepetitionsAt (d L : ℝ) (hd : 0 < d)
    (p : Primitive Γ × ℕ) :
    p ∈ actualOrientedNoncoreRepetitionsAt Γ hf d L ↔
      2*d ≤ length Γ p.1 ∧ ((p.2 : ℝ)+1)*length Γ p.1 ≤ L := by
  classical
  rw [actualOrientedNoncoreRepetitionsAt,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨Finset.mem_product.mpr ⟨?_,?_⟩,h⟩⟩
  · rw [mem_actualOrientedShortPrimitives]
    have hp : 0 < length Γ p.1 := (by positivity : 0 < 2*d).trans_le h.1
    have hn : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hn hp.le]
  · apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    have hn : (p.2 : ℝ) ≤ max L 0 / (2*d) := by
      apply (le_div_iff₀ (by positivity : 0 < 2*d)).mpr
      have hfactor : 0 ≤ (p.2 : ℝ)+1 := by positivity
      calc
        _ ≤ ((p.2 : ℝ)+1)*(2*d) := by linarith
        _ ≤ ((p.2 : ℝ)+1)*length Γ p.1 := mul_le_mul_of_nonneg_left h.1 hfactor
        _ ≤ L := h.2
        _ ≤ max L 0 := le_max_left _ _
    exact_mod_cast hn.trans (Nat.le_ceil _)

/-- The original oriented estimates for every choice of the fixed small radius.
The constant depending on that radius precedes the surface and the cutoff. -/
theorem actual_oriented_counts_at_margulis_radius (d : ℝ) (hd : 0 < d) (hdε : d ≤ epsilon) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
      [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤),
      (∀ L : ℝ, 0 ≤ L →
        (((actualOrientedShortPrimitives Γ hf L).filter
          (fun p => 2*d ≤ length Γ p)).card : ℝ) ≤
          C*(OrbitSurface.area Γ univ).toReal*Real.exp L ∧
        ((actualOrientedNoncoreRepetitionsAt Γ hf d L).card : ℝ) ≤
          C*(OrbitSurface.area Γ univ).toReal*(L+1)*Real.exp L) ∧
      (((actualOrientedShortPrimitives Γ hf (2*d)).filter
        (fun p => length Γ p < 2*d)).card : ℝ) ≤ C*(OrbitSurface.area Γ univ).toReal := by
  classical
  obtain ⟨A,hA,hcount⟩ := actual_oriented_primitive_repetition_and_core_counts
  let E : ℝ := 1/(2*d)+2
  have hE : 1 ≤ E := by dsimp [E]; linarith [show 0 ≤ 1/(2*d) by positivity]
  let C := A*E
  have hC : 0 < C := mul_pos hA (by linarith)
  have hAC : A ≤ C := by dsimp [C]; nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hE)]
  refine ⟨C,hC,?_⟩
  intro Δ _ _ hFinite
  let S := (OrbitSurface.area Δ univ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  obtain ⟨hPrim,hCore⟩ := hcount Δ hFinite
  refine ⟨?_,?_⟩
  · intro L hL
    have hcap : ((Nat.ceil (max L 0/(2*d))+1 : ℕ) : ℝ) ≤ E*(L+1) := by
      rw [max_eq_left hL,Nat.cast_add,Nat.cast_one]
      calc
        _ ≤ L/(2*d)+2 := by
          have hceil := Nat.ceil_lt_add_one (show 0 ≤ L/(2*d) by positivity)
          linarith
        _ ≤ _ := by
          dsimp [E]
          rw [div_eq_mul_inv, one_div]
          nlinarith [show 0 ≤ (2*d)⁻¹ by positivity]
    have hb : ((actualOrientedNoncoreRepetitionsAt Δ hFinite d L).card : ℝ) ≤
        ((actualOrientedShortPrimitives Δ hFinite L).card : ℝ) *
          ((Nat.ceil (max L 0/(2*d))+1 : ℕ) : ℝ) := by
      have hb' : (actualOrientedNoncoreRepetitionsAt Δ hFinite d L).card ≤
          (actualOrientedShortPrimitives Δ hFinite L).card *
            (Nat.ceil (max L 0/(2*d))+1) :=
        (Finset.card_filter_le _ _).trans_eq (by
          simp only [Finset.product_eq_sprod,Finset.card_product,Finset.card_range])
      exact_mod_cast hb'
    have hp := (hPrim L hL).1
    refine ⟨?_,?_⟩
    · exact (by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ _).trans
        (hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hS)
          (Real.exp_nonneg _)))
    · calc
        _ ≤ _ := hb
        _ ≤ (A*S*Real.exp L)*(E*(L+1)) := mul_le_mul hp hcap (by positivity) (by positivity)
        _ = _ := by dsimp [C]; ring
  · have hsub : ((actualOrientedShortPrimitives Δ hFinite (2*d)).filter
        (fun p => length Δ p < 2*d)) ⊆
        ((actualOrientedShortPrimitives Δ hFinite (2*epsilon)).filter
          (fun p => length Δ p < 2*epsilon)) := by
      intro p hp
      rw [Finset.mem_filter,mem_actualOrientedShortPrimitives] at hp ⊢
      have hh : 2*d ≤ 2*epsilon := by linarith
      exact ⟨hp.1.trans hh,hp.2.trans_le hh⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans
      (hCore.trans (mul_le_mul_of_nonneg_right hAC hS))

/-- The original one-orientation orbital summand has half the unoriented
coefficient. Restrict to the literal oriented cores at the chosen radius. -/
def orientedShortCoreHeatTailAt (d : ℝ) (chi : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∑ p ∈ (actualOrientedShortPrimitives Γ hf (2*d)).filter (fun p => length Γ p < 2*d),
    (1/2 : ℂ) * ∑' k : ℕ, cutoffHeatRepetition (length Γ p) chi z k

theorem actual_oriented_short_core_heat_tail_at (d : ℝ) (hd : 0 < d) (hdε : d ≤ epsilon)
    (K : Set ℂ) (hK : IsCompact K) (hKre : ∀ z ∈ K, 0 < z.re) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
      [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤),
      ∀ B : ℝ, 2 ≤ B → ∀ chi : ℝ → ℝ, (∀ u, 0 ≤ chi u ∧ chi u ≤ 1) →
      (∀ u, 0 ≤ u → u ≤ B → chi u = 1) → ∀ z ∈ K,
      ‖orientedShortCoreHeatTailAt Γ hf d chi z‖ ≤
        C*(OrbitSurface.area Γ univ).toReal*Real.exp (-c*B^2) := by
  classical
  obtain ⟨A,hA,hcount⟩ := actual_oriented_counts_at_margulis_radius d hd hdε
  obtain ⟨C,c,hC,hc,hkernel⟩ := geodesicHeatKernel_uniform_gaussian K hK hKre
  let U : ℝ := (C/Real.sinh 1)*(Real.sqrt (Real.pi/(c/2))/2)
  have hU : 0 < U := mul_pos (div_pos hC (Real.sinh_pos_iff.mpr (by norm_num)))
    (half_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos (half_pos hc))))
  refine ⟨A*U,c/2,mul_pos hA hU,half_pos hc,?_⟩
  intro Δ _ _ hFinite B hB chi hchi hone z hz
  let S := (actualOrientedShortPrimitives Δ hFinite (2*d)).filter (fun p => length Δ p < 2*d)
  have hs : (S.card : ℝ) ≤ A*(OrbitSurface.area Δ univ).toReal := (hcount Δ hFinite).2
  have hp (p : Primitive Δ) : 0 < length Δ p := by
    change 0 < WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.Classes.length Δ (forget Δ p)
    exact WP.Geometry.HyperbolicModel.PrimitiveAxisBridge.Classes.length_pos Δ _
  change ‖∑ p ∈ S, (1/2 : ℂ)*∑' k : ℕ, cutoffHeatRepetition (length Δ p) chi z k‖ ≤ _
  calc
    _ ≤ ∑ p ∈ S, ‖(1/2 : ℂ)*∑' k : ℕ, cutoffHeatRepetition (length Δ p) chi z k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, U*Real.exp (-(c/2)*B^2) := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_mul]
      have hhalf : ‖(1/2 : ℂ)‖ ≤ 1 := by norm_num [norm_div]
      have hrep := (cutoffHeatRepetition_summable_tail (length Δ p) B C c
        (hp p) hB hC hc chi hchi hone z (hkernel z hz)).2
      simpa only [one_mul] using
        mul_le_mul hhalf hrep (norm_nonneg _) (by positivity : 0 ≤ (1:ℝ))
    _ = (S.card : ℝ)*(U*Real.exp (-(c/2)*B^2)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (A*(OrbitSurface.area Δ univ).toReal)*(U*Real.exp (-(c/2)*B^2)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

end WP.V5.Stage1.OrbitalGaussian
