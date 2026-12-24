import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.RepeatedCatalogue
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.OrbitalSum

/-! Literal finite oriented primitive and repetition counts for the
orbital heat-tail argument. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Stage1.OrbitalGaussian

open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.External.HyperbolicPacking
open WP.Geometry.ActualOrientedPrimitive

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- The literal oriented catalogue. The two orientations are distinct
points of the actual conjugacy quotient. -/
def actualOrientedShortPrimitives (L : ℝ) : Finset (Primitive Γ) :=
  ((ActualSurface.shortClassesOfFiniteArea Γ hf L).product (Finset.univ : Finset Bool)).map
    (twoSheetEquiv Γ).toEmbedding

@[simp] theorem mem_actualOrientedShortPrimitives (L : ℝ) (p : Primitive Γ) :
    p ∈ actualOrientedShortPrimitives Γ hf L ↔ length Γ p ≤ L := by
  unfold actualOrientedShortPrimitives
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,hp,rfl⟩
    rw [Equiv.toEmbedding_apply,length_twoSheetEquiv]
    exact (ActualSurface.mem_shortClassesOfFiniteArea Γ hf L a).mp (Finset.mem_product.mp hp).1
  · intro hp
    let q := (twoSheetEquiv Γ).symm p
    have hq : twoSheetEquiv Γ q = p := Equiv.apply_symm_apply _ _
    have hLength : Classes.length Γ q.1 = length Γ p := by
      rw [← hq]
      exact (length_twoSheetEquiv Γ q.1 q.2).symm
    exact ⟨q,Finset.mem_product.mpr ⟨(ActualSurface.mem_shortClassesOfFiniteArea Γ hf L q.1).mpr
      (hLength.trans_le hp),Finset.mem_univ _⟩,hq⟩

/-- Both orientations of every original noncore repetition whose
physical total length is within the cutoff. -/
def actualOrientedNoncoreRepetitions (L : ℝ) : Finset (Primitive Γ × ℕ) :=
  ((actualNoncoreRepetitions Γ hf L).product (Finset.univ : Finset Bool)).map
    (repetitionEquiv Γ).toEmbedding

@[simp] theorem mem_actualOrientedNoncoreRepetitions (L : ℝ) (p : Primitive Γ × ℕ) :
    p ∈ actualOrientedNoncoreRepetitions Γ hf L ↔
      2*epsilon ≤ length Γ p.1 ∧ ((p.2 : ℝ)+1)*length Γ p.1 ≤ L := by
  unfold actualOrientedNoncoreRepetitions
  rw [Finset.mem_map]
  let e := repetitionEquiv Γ
  constructor
  · rintro ⟨q,hq,rfl⟩
    have h := (mem_actualNoncoreRepetitions Γ hf L q.1.1 q.1.2).mp (Finset.mem_product.mp hq).1
    have hread := forget_repetitionEquiv Γ q
    have hLength : length Γ (e q).1 = Classes.length Γ q.1.1 :=
      congrArg (fun a : Classes.Primitive Γ × ℕ => Classes.length Γ a.1) hread
    have hRep := congrArg Prod.snd hread
    change 2*epsilon ≤ length Γ (e q).1 ∧ ((e q).2+1:ℝ)*length Γ (e q).1 ≤ L
    rw [hLength,hRep]
    exact h
  · intro hp
    let q := e.symm p
    have hq : e q = p := Equiv.apply_symm_apply _ _
    have hread := forget_repetitionEquiv Γ q
    change (forget Γ (e q).1,(e q).2) = q.1 at hread
    rw [hq] at hread
    have hLength : length Γ p.1 = Classes.length Γ q.1.1 :=
      congrArg (fun a : Classes.Primitive Γ × ℕ => Classes.length Γ a.1) hread
    have hRep := congrArg Prod.snd hread
    rw [hLength,hRep] at hp
    exact ⟨q,Finset.mem_product.mpr ⟨(mem_actualNoncoreRepetitions Γ hf L q.1.1 q.1.2).mpr hp,
      Finset.mem_univ _⟩,hq⟩

/-- The original oriented count and repetition bounds, and the linear
physical-area bound for the genuinely short cores. -/
theorem actual_oriented_primitive_repetition_and_core_counts :
    ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
      [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤),
      (∀ L : ℝ, 0 ≤ L →
        ((actualOrientedShortPrimitives Γ hf L).card : ℝ) ≤
          C*(OrbitSurface.area Γ univ).toReal*Real.exp L ∧
        ((actualOrientedNoncoreRepetitions Γ hf L).card : ℝ) ≤
          C*(OrbitSurface.area Γ univ).toReal*(L+1)*Real.exp L) ∧
      (((actualOrientedShortPrimitives Γ hf (2*epsilon)).filter
        (fun p => length Γ p < 2*epsilon)).card : ℝ) ≤ C*(OrbitSurface.area Γ univ).toReal := by
  obtain ⟨C₁,hC₁,hCount⟩ := actual_complete_primitive_count_linear_exp
  obtain ⟨C₂,hC₂,hRep⟩ := actual_noncore_repetition_count_linear_exp
  have hε : 0 ≤ 2*epsilon := by norm_num [epsilon]
  have hD : 1 ≤ Real.exp (2*epsilon) := by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr hε
  let C := 2*(C₁*Real.exp (2*epsilon)+C₂)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁' : 2*C₁ ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hC₁.le (sub_nonneg.mpr hD)]
  have hC₂' : 2*C₂ ≤ C := by dsimp [C]; linarith [mul_pos hC₁ (Real.exp_pos (2*epsilon))]
  refine ⟨C,hC,?_⟩
  intro Δ _ _ hFinite
  let S := (OrbitSurface.area Δ univ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hPrim (L : ℝ) (hL : 0 ≤ L) :
      ((actualOrientedShortPrimitives Δ hFinite L).card : ℝ) ≤ 2*C₁*S*Real.exp L := by
    simp only [actualOrientedShortPrimitives,Finset.card_map,Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,
      Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ (C₁*S*Real.exp L)*2 := mul_le_mul_of_nonneg_right (hCount Δ hFinite L hL) (by norm_num)
      _ = _ := by ring
  refine ⟨?_,?_⟩
  · intro L hL
    refine ⟨(hPrim L hL).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁' hS) (Real.exp_nonneg _)),?_⟩
    simp only [actualOrientedNoncoreRepetitions,Finset.card_map,Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,
      Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ (C₂*S*(L+1)*Real.exp L)*2 := mul_le_mul_of_nonneg_right (hRep Δ hFinite L hL) (by norm_num)
      _ = 2*C₂*S*(L+1)*Real.exp L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₂' hS) (by linarith)) (Real.exp_nonneg _)
  · calc
      _ ≤ ((actualOrientedShortPrimitives Δ hFinite (2*epsilon)).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      _ ≤ 2*C₁*S*Real.exp (2*epsilon) := hPrim _ hε
      _ = (2*(C₁*Real.exp (2*epsilon)))*S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hS

end WP.V5.Stage1.OrbitalGaussian
