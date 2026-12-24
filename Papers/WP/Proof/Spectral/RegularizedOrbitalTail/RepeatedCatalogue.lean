import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.ActualCount

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped BigOperators MatrixGroups UpperHalfPlane Topology ENNReal
namespace WP.V5.Stage1.OrbitalGaussian
open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.External.HyperbolicPacking

/-- Exact non-short-core primitive/repetition pairs through a physical
repetition-length cutoff. The finite box is derived from ell>=2*epsilon. -/
def actualNoncoreRepetitions (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ≠⊤) (L : ℝ) : Finset ((Classes.Primitive Γ)×ℕ) := by
  classical
  exact ((ActualSurface.shortClassesOfFiniteArea Γ hf L).product
    (Finset.range (Nat.ceil (2*max L 0)+1))).filter
      (fun p=>2*epsilon≤Classes.length Γ p.1 ∧
        ((p.2 : ℝ)+1)*Classes.length Γ p.1≤L)

lemma mem_actualNoncoreRepetitions (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ≠⊤)
    (L : ℝ) (gamma : Classes.Primitive Γ) (n : ℕ) :
    (gamma,n)∈actualNoncoreRepetitions Γ hf L ↔
      2*epsilon≤Classes.length Γ gamma ∧ ((n : ℝ)+1)*Classes.length Γ gamma≤L := by
  classical
  rw [actualNoncoreRepetitions,Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨Finset.mem_product.mpr ⟨?_,?_⟩,h⟩
    · apply (ActualSurface.mem_shortClassesOfFiniteArea Γ hf L gamma).mpr
      have hp:=Classes.length_pos Γ gamma
      change Classes.length Γ gamma≤L
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      have heps : 2*epsilon=(1/2 : ℝ) := by norm_num [epsilon]
      have hlength : (1/2 : ℝ)≤Classes.length Γ gamma := by simpa only [heps] using h.1
      have hmul:=mul_le_mul_of_nonneg_left hlength
        (show 0≤(n : ℝ)+1 by positivity)
      have hn : (n : ℝ)≤2*max L 0 := by nlinarith [le_max_left L 0]
      exact_mod_cast hn.trans (Nat.le_ceil (2*max L 0))

/-- An exact finite box bound; no enumeration/count property is assumed. -/
lemma actualNoncoreRepetitions_card_le (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ≠⊤) (L : ℝ) :
    (actualNoncoreRepetitions Γ hf L).card≤
      (ActualSurface.shortClassesOfFiniteArea Γ hf L).card*(Nat.ceil (2*max L 0)+1) := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp only [Finset.product_eq_sprod,Finset.card_product,Finset.card_range])

/-- Include ALL actual repetitions. Constants precede the complete finite-area
surface, and growth is exactly polynomial times e^L, with actual area. -/
theorem actual_noncore_repetition_count_linear_exp :
    ∃C : ℝ,0<C ∧ ∀(Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
      (hf : OrbitSurface.area Γ univ≠⊤),∀L : ℝ,0≤L →
        ((actualNoncoreRepetitions Γ hf L).card : ℝ)≤
          C*(OrbitSurface.area Γ univ).toReal*(L+1)*Real.exp L := by
  obtain ⟨C,hC,hcount⟩:=actual_complete_primitive_count_linear_exp
  refine ⟨2*C,by positivity,?_⟩
  intro Γ _ _ hf L hL
  have hb : ((Nat.ceil (2*max L 0)+1 : ℕ) : ℝ)≤2*(L+1) := by
    rw [max_eq_left hL,Nat.cast_add,Nat.cast_one]
    have hh:=Nat.ceil_lt_add_one (show 0≤2*L by positivity)
    linarith
  have hp:=hcount Γ hf L hL
  have hc : ((actualNoncoreRepetitions Γ hf L).card : ℝ)≤
      ((ActualSurface.shortClassesOfFiniteArea Γ hf L).card : ℝ)*
        ((Nat.ceil (2*max L 0)+1 : ℕ) : ℝ) := by
    exact_mod_cast actualNoncoreRepetitions_card_le Γ hf L
  calc
    _ ≤ _ := hc
    _ ≤ (C*(OrbitSurface.area Γ univ).toReal*Real.exp L)*(2*(L+1)) :=
      mul_le_mul hp hb (by positivity) (by positivity)
    _ = _ := by ring

end WP.V5.Stage1.OrbitalGaussian
