import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.SourceRepetitions
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy

/-! The original hyperbolic deck classes are indexed by actual oriented
primitive classes and genuine positive power indices. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Spectral.ActualTraceDeterministic

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.ActualOrientedPrimitive
open Axial Axial.Classification Axial.Uniqueness Axial.AxisClassification Axial.PrimitiveRoots
open Set
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] in
theorem source_orientedDeck_hyperbolic (j : Primitive Γ) :
    2 < |Matrix.trace (deckElement Γ j:SL(2, ℝ)).val| :=
  representedAxis_hyperbolic Γ (rawRepresentative Γ j) (deckElement Γ j)
    ((deckEquiv Γ).apply_symm_apply _).symm

omit [DiscreteTopology Γ] in
theorem source_orientedDeck_primitive (j : Primitive Γ) :
    ∀ a : Γ, ∀ k : ℕ, 2 ≤ k → a^k ≠ deckElement Γ j := by
  intro a k hk he
  apply (rawRepresentative Γ j).primitive (deckEquiv Γ a) k hk
  simpa only [map_pow,deckElement,MulEquiv.apply_symm_apply] using congrArg (deckEquiv Γ) he

omit [DiscreteTopology Γ] in
theorem source_orientedDeck_length (j : Primitive Γ) :
    translationLength (deckElement Γ j:SL(2, ℝ)) = length Γ j := by
  rw [← rawRepresentative_period Γ j]
  exact (representedAxis_period_eq Γ (rawRepresentative Γ j) (deckElement Γ j)
    ((deckEquiv Γ).apply_symm_apply _).symm).symm

omit [DiscreteTopology Γ] in
theorem source_oriented_positive_power_hyperbolic (j : Primitive Γ) (k : ℕ) :
    2 < |Matrix.trace ((deckElement Γ j^(k+1):Γ):SL(2, ℝ)).val| :=
  hyperbolic_of_positive_axis _ (rawRepresentative Γ j).axis (rawRepresentative Γ j).isometry
    (((k:ℝ)+1)*length Γ j) (mul_pos (by positivity) (length_pos Γ j))
    (positive_power_translates Γ j k)

private theorem source_oriented_powers_equal_key
    (i j : Primitive Γ) (k m : ℕ) (g : Γ)
    (he : g * (deckElement Γ i) ^ (k + 1) * g⁻¹ = (deckElement Γ j) ^ (m + 1)) :
    i = j ∧ k = m := by
  let a := deckElement Γ i
  let b := deckElement Γ j
  let c := g*a*g⁻¹
  have hC : Commute c (b^(m+1)) := by
    have h := ((Commute.refl a).pow_right (k+1)).map (MulAut.conj g).toMonoidHom
    change Commute c ((MulAut.conj g) (a^(k+1))) at h
    rwa [MulAut.conj_apply,he] at h
  have hb := source_orientedDeck_hyperbolic Γ j
  have hP := source_orientedDeck_primitive Γ j
  obtain ⟨s,hs⟩ := (commute_iff_zpow_of_primitive_root Γ (b^(m+1)) b hb hP
      (m+1) (Nat.succ_pos m) rfl c).mp hC
  have hc₀ : c ≠ 1 := by
    have hA := source_orientedDeck_hyperbolic Γ i
    have hA₀ : a ≠ 1 := by
      intro hh
      change 2 < |Matrix.trace (a : SL(2, ℝ)).val| at hA
      rw [hh] at hA
      norm_num [Matrix.trace,Fin.sum_univ_two] at hA
    change (MulAut.conj g) a ≠ 1
    rw [← map_one (MulAut.conj g)]
    exact (MulAut.conj g).injective.ne hA₀
  have hcP := primitive_conjugate g a (source_orientedDeck_primitive Γ i)
  have hk : c^(k+1) = b^(m+1) := by
    unfold c
    rw [← MulAut.conj_apply, ← map_pow, MulAut.conj_apply]
    exact he
  have hExp : s * (k+1:ℕ) = (m+1:ℕ) := by
    have hPow := hk
    rw [hs,← zpow_natCast,← zpow_mul,← zpow_natCast] at hPow
    let a₀ := (rawRepresentative Γ j).axis
    let L := length Γ j
    have hAct (r : ℤ) : ((b^r : Γ):SL(2, ℝ)) • a₀ 0 = a₀ ((r:ℝ)*L) := by
      rw [Subgroup.coe_zpow]
      simpa only [zero_add] using zpow_smul_axis b a₀ L (deckElement_translates Γ j) r 0
    have hh := congrArg (fun x : Γ => (x:SL(2, ℝ)) • a₀ 0) hPow
    rw [hAct,hAct] at hh
    have h := (rawRepresentative Γ j).isometry.injective hh
    exact_mod_cast (mul_right_cancel₀ (length_pos Γ j).ne' h)
  have hs₁ : s = 1 := by
    rcases primitive_zpow_exponent b c hc₀ hcP s hs with hs' | hs'
    · exact hs'
    · rw [hs'] at hExp
      push_cast at hExp
      omega
  have hcd : b = g*a*g⁻¹ := by
    simpa only [c,hs₁,zpow_one] using hs.symm
  have hClass : classOf Γ (rawRepresentative Γ i) = classOf Γ (rawRepresentative Γ j) := by
    apply (class_eq_iff Γ _ _).mpr
    refine ⟨deckEquiv Γ g,?_⟩
    simpa only [a,b,deckElement,map_mul,map_inv,MulEquiv.apply_symm_apply] using
      congrArg (deckEquiv Γ) hcd
  refine ⟨(rawRepresentative_class Γ i).symm.trans
    (hClass.trans (rawRepresentative_class Γ j)),?_⟩
  rw [hs₁,one_mul] at hExp
  exact_mod_cast (Nat.succ.inj (by exact_mod_cast hExp : k+1=m+1))

/-- The original oriented short-geodesic catalogue covers all hyperbolic
conjugacy classes with a unique oriented primitive and repetition. -/
theorem source_hyperbolic_conjugacy_key (a : Γ)
    (ha : 2 < |Matrix.trace (a : SL(2, ℝ)).val|) :
    ∃! p : Primitive Γ × ℕ, ∃ g : Γ, a = g*(deckElement Γ p.1)^(p.2+1)*g⁻¹ := by
  obtain ⟨b,k,hk,hPrim,hb,he,_,_⟩ := exists_primitive_root_with_centralizer Γ a ha
  let u := primitiveAxis Γ b hb hPrim
  let j := classOf Γ u
  have hJ : classOf Γ (rawRepresentative Γ j) = classOf Γ u := rawRepresentative_class Γ j
  obtain ⟨v,hv⟩ := (class_eq_iff Γ _ _).mp hJ
  let g := (deckEquiv Γ).symm v
  have hB : b = g*deckElement Γ j*g⁻¹ := by
    apply (deckEquiv Γ).injective
    simpa only [u,primitiveAxis,g,deckElement,map_mul,map_inv,MulEquiv.apply_symm_apply] using hv
  have hA : a = g*(deckElement Γ j)^((k-1)+1)*g⁻¹ := by
    rw [Nat.sub_add_cancel (Nat.succ_le_iff.mpr hk), he, hB]
    exact (map_pow (MulAut.conj g).toMonoidHom (deckElement Γ j) k).symm
  refine ⟨(j,k-1),⟨g,hA⟩,?_⟩
  rintro ⟨i,m⟩ ⟨y,hy⟩
  have hh : (g⁻¹*y)*(deckElement Γ i)^(m+1)*(g⁻¹*y)⁻¹ =
      (deckElement Γ j)^((k-1)+1) := calc
    _ = g⁻¹*(y*(deckElement Γ i)^(m+1)*y⁻¹)*g := by group
    _ = g⁻¹*a*g := by rw [hy]
    _ = _ := by rw [hA]; group
  obtain ⟨hi,hm⟩ := source_oriented_powers_equal_key Γ i j m (k-1) (g⁻¹*y) hh
  exact Prod.ext hi hm

omit [DiscreteTopology Γ] in
/-- The genuine trace length of a positive repetition bounds its
displacement from below at every lift, even after conjugation. -/
theorem source_hyperbolic_power_length_le_displacement (j : Primitive Γ) (k : ℕ)
    (g : Γ) (z : ℍ) :
    ((k:ℝ)+1)*length Γ j ≤ dist z ((g*(deckElement Γ j)^(k+1)*g⁻¹ : Γ) • z) := by
  let a := (rawRepresentative Γ j).axis
  let p := fun t => (g:SL(2, ℝ)) • a t
  let d := (g*(deckElement Γ j)^(k+1)*g⁻¹ : Γ)
  have hp : Isometry p := (isometry_smul ℍ (g:SL(2, ℝ))).comp (rawRepresentative Γ j).isometry
  have htr (t : ℝ) : (d:SL(2, ℝ)) • p t = p (t+((k:ℝ)+1)*length Γ j) := by
    dsimp only [d,p]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul]
    rw [positive_power_translates Γ j k t]
  exact period_le_displacement d p hp _ (mul_pos (by positivity) (length_pos Γ j)) htr z

end WP.V5.Spectral.ActualTraceDeterministic
