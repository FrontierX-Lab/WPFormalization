import Papers.WP.Proof.Geometry.ActualPantsReflectionTrace
import Papers.WP.Proof.Geometry.FiniteReflectionChamberMarking
import Papers.WP.Proof.Geometry.DeckCentralizer

/-! The original free two-generator reflection deck group with all three
prescribed boundary traces and their actual hyperbolic lengths. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Matrix Topology
open Set

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.ConvexDomain

private def threeMirrorLabel : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

private theorem threeMirrorLabel_injective : Function.Injective threeMirrorLabel := by
  intro i j h
  rcases i with _ | a <;> rcases j with _ | b
  · rfl
  · cases b <;> simp [threeMirrorLabel] at h
  · cases a <;> simp [threeMirrorLabel] at h
  · cases a <;> cases b <;> simp_all [threeMirrorLabel]

/-- The literal marked products for the three ends in length order.
The distinguished mirror is the inner concentric mirror. -/
def prescribedPantsEndWords : Fin 3 → FreeGroup Bool :=
  ![(FreeGroup.of false)⁻¹, (FreeGroup.of true)⁻¹, FreeGroup.of true * (FreeGroup.of false)⁻¹]

theorem prescribedPantsEndWords_ne_one (i : Fin 3) : prescribedPantsEndWords i ≠ 1 := by
  fin_cases i
  · change (FreeGroup.of false)⁻¹ ≠ 1
    exact inv_ne_one.mpr (FreeGroup.of_ne_one false)
  · change (FreeGroup.of true)⁻¹ ≠ 1
    exact inv_ne_one.mpr (FreeGroup.of_ne_one true)
  · change FreeGroup.of true * (FreeGroup.of false)⁻¹ ≠ 1
    intro h
    have he : FreeGroup.of true = FreeGroup.of false := calc
      _ = (FreeGroup.of true * (FreeGroup.of false)⁻¹) * FreeGroup.of false := by group
      _ = _ := by rw [h, one_mul]
    have hTF : true = false := FreeGroup.of_injective he
    contradiction

theorem actual_deck_parabolic_of_abs_trace_eq_two (Γ : Subgroup SL(2, ℝ))
    [IsCancelSMul Γ ℍ] (a : Γ) (ha : a ≠ 1)
    (hTrace : |Matrix.trace a.val.val| = 2) : a.val.val.IsParabolic := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h
    have h00 : a.val 0 0 = c := by
      rw [← hc]
      simp
    have h11 : a.val 1 1 = c := by
      rw [← hc]
      simp
    have h01 : a.val 0 1 = 0 := by
      rw [← hc]
      simp
    have h10 : a.val 1 0 = 0 := by
      rw [← hc]
      simp
    rcases WP.Geometry.HyperbolicThin.nonscalar_of_nontrivial_deck Γ a ha with hn | hn | hn
    · exact hn (h00.trans h11.symm)
    · exact hn h01
    · exact hn h10
  · rw [Matrix.discr_fin_two, a.val.property]
    have hSq := congrArg (fun x : ℝ => x ^ 2) hTrace
    rw [sq_abs] at hSq
    linarith only [hSq]

theorem translationLength_eq_prescribed_trace (A : SL(2, ℝ)) (ell : ℝ) (hell : 0 < ell)
    (hA : |Matrix.trace A.val| = 2 * Real.cosh (ell / 2)) :
    translationLength A = ell := by
  have hH : 2 < |Matrix.trace A.val| := by
    rw [hA]
    have hC := Real.one_lt_cosh.mpr (show ell / 2 ≠ 0 by positivity)
    linarith
  rw [translationLength_eq_traceLength A hH, traceLength, hA]
  rw [show 2 * Real.cosh (ell / 2) / 2 = Real.cosh (ell / 2) by ring,
    Real.arcosh_cosh (by positivity)]
  ring

private theorem threeMirrorLabel_surjective : Function.Surjective threeMirrorLabel := by
  intro i
  fin_cases i
  · exact ⟨none, rfl⟩
  · exact ⟨some false, rfl⟩
  · exact ⟨some true, rfl⟩

private theorem wallEvenSL_congr_chamber (C D : Set ℍ) (h : C = D)
    (o : ℍ) (hoC : o ∈ interior C) (hoD : o ∈ interior D) :
    wallEvenSL (⊥ : Subgroup SL(2, ℝ)) C o hoC =
      wallEvenSL (⊥ : Subgroup SL(2, ℝ)) D o hoD := by
  cases h
  rfl

set_option maxHeartbeats 1400000 in
-- Literal reindexing of the determinant-one subgroup unfolds both dependent chamber proofs.
/-- The same three labelled mirror products give the exact original free
marking in the original index order of the chamber. -/
theorem prescribed_pants_marking_of_mirror_pairs (P : Fin 3 → SL(2, ℝ)) (o : ℍ)
    (ho : ∀ i, 0 < ((P i)⁻¹ • o).re)
    (hDisjoint : Pairwise fun i j =>
      Disjoint {z : ℍ | ((P i)⁻¹ • z).re ≤ 0} {z : ℍ | ((P j)⁻¹ • z).re ≤ 0})
    (A : Fin 3 → SL(2, ℝ))
    (hA₀ : Matrix.SpecialLinearGroup.mapGL ℝ (A 0) = reflectionLift (P 0) * reflectionLift (P 1))
    (hA₁ : Matrix.SpecialLinearGroup.mapGL ℝ (A 1) = reflectionLift (P 0) * reflectionLift (P 2))
    (hA₂ : Matrix.SpecialLinearGroup.mapGL ℝ (A 2) = reflectionLift (P 2) * reflectionLift (P 1)) :
    ∃ f : FreeGroup Bool ≃* finiteReflectionChamberEvenGroup P o ho,
      ∀ i, (f (prescribedPantsEndWords i)).val = A i := by
  let Q := P ∘ threeMirrorLabel
  have hQ : Pairwise fun i j =>
      Disjoint {z : ℍ | ((Q i)⁻¹ • z).re ≤ 0} {z : ℍ | ((Q j)⁻¹ • z).re ≤ 0} :=
    fun _ _ hn => hDisjoint (fun he => hn (threeMirrorLabel_injective he))
  have hQo (i : Option Bool) : 0 < ((Q i)⁻¹ • o).re := ho (threeMirrorLabel i)
  let B : Bool → SL(2, ℝ) := fun b => if b then (A 1)⁻¹ else (A 0)⁻¹
  have hB (b : Bool) : Matrix.SpecialLinearGroup.mapGL ℝ (B b) =
      reflectionLift (Q (some b)) * reflectionLift (Q none) := by
    cases b
    · change Matrix.SpecialLinearGroup.mapGL ℝ (A 0)⁻¹ = _
      rw [map_inv, hA₀, mul_inv_rev, inv_eq_of_mul_eq_one_right (reflectionLift_sq (P 1)),
        inv_eq_of_mul_eq_one_right (reflectionLift_sq (P 0))]
      rfl
    · change Matrix.SpecialLinearGroup.mapGL ℝ (A 1)⁻¹ = _
      rw [map_inv, hA₁, mul_inv_rev, inv_eq_of_mul_eq_one_right (reflectionLift_sq (P 2)),
        inv_eq_of_mul_eq_one_right (reflectionLift_sq (P 0))]
      rfl
  have hA₂' : (A 1)⁻¹ * A 0 = A 2 := by
    apply Matrix.SpecialLinearGroup.mapGL_injective (S := ℝ)
    rw [map_mul, map_inv, hA₀, hA₁, hA₂, mul_inv_rev,
      inv_eq_of_mul_eq_one_right (reflectionLift_sq (P 2)),
      inv_eq_of_mul_eq_one_right (reflectionLift_sq (P 0))]
    calc
      _ = reflectionLift (P 2) * ((reflectionLift (P 0) * reflectionLift (P 0)) *
          reflectionLift (P 1)) := by simp only [mul_assoc]
      _ = _ := by rw [reflectionLift_sq, one_mul]
  have hC : finiteReflectionChamber Q = finiteReflectionChamber P := by
    ext z
    constructor
    · intro hz j
      obtain ⟨i, rfl⟩ := threeMirrorLabel_surjective j
      exact hz i
    · exact fun hz i => hz (threeMirrorLabel i)
  have hΓ : finiteReflectionChamberEvenGroup Q o hQo = finiteReflectionChamberEvenGroup P o ho :=
    wallEvenSL_congr_chamber _ _ hC o _ _
  obtain ⟨f₀, hf₀⟩ := finiteReflectionChamberEvenGroup_marking Q hQ o hQo B hB
  have hWords (i : Fin 3) : (f₀ (prescribedPantsEndWords i)).val = A i := by
    fin_cases i
    · change (f₀ ((FreeGroup.of false)⁻¹)).val = A 0
      rw [map_inv, Subgroup.coe_inv, hf₀]
      exact inv_inv _
    · change (f₀ ((FreeGroup.of true)⁻¹)).val = A 1
      rw [map_inv, Subgroup.coe_inv, hf₀]
      exact inv_inv _
    · change (f₀ (FreeGroup.of true * (FreeGroup.of false)⁻¹)).val = A 2
      rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hf₀, hf₀]
      change (A 1)⁻¹ * ((A 0)⁻¹)⁻¹ = A 2
      rw [inv_inv, hA₂']
  refine ⟨f₀.trans (MulEquiv.subgroupCongr hΓ), fun i => ?_⟩
  exact (MulEquiv.subgroupCongr_apply hΓ (f₀ (prescribedPantsEndWords i))).trans (hWords i)

/-- Every triple with one specified positive length and two nonnegative lengths
has an actual free, discrete, proper hyperbolic realization. The three
specified words have precisely those absolute traces, positive periods,
and genuine parabolic action at zero length. -/
theorem exists_prescribed_pants_marked_reflection_deck
    (ell₀ ell₁ ell₂ : ℝ) (h₀ : 0 < ell₀) (h₁ : 0 ≤ ell₁) (h₂ : 0 ≤ ell₂) :
    ∃ (Γ : Subgroup SL(2, ℝ)) (f : FreeGroup Bool ≃* Γ),
      DiscreteTopology Γ ∧ IsCancelSMul Γ ℍ ∧ ProperSMul Γ ℍ ∧
      ∀ i : Fin 3,
        let L : Fin 3 → ℝ := ![ell₀, ell₁, ell₂]
        let A := (f (prescribedPantsEndWords i)).val
        |Matrix.trace A.val| = 2 * Real.cosh (L i / 2) ∧
          (0 < L i → translationLength A = L i) ∧
          (L i = 0 → A.val.IsParabolic) := by
  obtain ⟨P, o, A, ho, hDisjoint, _, _, _, _, hTrace, hA₀, hA₁, hA₂⟩ :=
    exists_prescribed_pants_mirror_deck ell₀ ell₁ ell₂ h₀ h₁ h₂
  obtain ⟨f, he⟩ := prescribed_pants_marking_of_mirror_pairs P o ho hDisjoint A hA₀ hA₁ hA₂
  obtain ⟨hD, hF, hProp⟩ := finiteReflectionChamberEvenGroup_geometry P hDisjoint o ho
  refine ⟨_, f, hD, hF, hProp, fun i => ?_⟩
  have ht : |Matrix.trace (f (prescribedPantsEndWords i)).val.val| =
      2 * Real.cosh (![ell₀, ell₁, ell₂] i / 2) := by rw [he i, hTrace]
  refine ⟨ht, fun hp => translationLength_eq_prescribed_trace _ _ hp ht, ?_⟩
  intro hz
  let := hF
  apply actual_deck_parabolic_of_abs_trace_eq_two _ (f (prescribedPantsEndWords i))
  · intro h
    exact prescribedPantsEndWords_ne_one i (f.injective (h.trans (map_one f).symm))
  · rw [ht, hz, zero_div, Real.cosh_zero, mul_one]

end WP.V5.Local.BorderedSource
