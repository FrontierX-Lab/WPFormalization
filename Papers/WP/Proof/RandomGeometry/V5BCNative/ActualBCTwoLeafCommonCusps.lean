import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafCommonDeck
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafOriginFoldProduct
import Papers.WP.Proof.Local.CoreMarking.Power
import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer
import Papers.WP.Proof.Local.GenuineCutFamily.Cusp

/-! The common original fold marking matches the complete cusp classes
on the two-leaf cell, with the same root and origin labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking WP.V5.Stage1.CyclicUnfold
open WP.V5.Local.BorderedSource (pslConjugateOrInverse_map)
open WP.V5.ReindexedCut (pslConjugate_symm pslConjugate_trans)

/-- A common based fold evaluated at the actual finite surface. -/
def bcTwoLeafBasedFold (p : ℝ × ℝ) (R : FiniteRealization (actualBCTwoLeafTree p)) (j : Fin 3) :
    Deck (actualBCTwoLeafCofinite p R).val :=
  actualFiniteLeafDeck R.geometry.atlas R.geometry.holonomy (bcTwoLeafFoldIndex p j)

/-- The remaining cusp word in the original root and child folds. -/
def bcTwoLeafOriginWord (p : ℝ × ℝ) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    Deck (actualBCTwoLeafCofinite p R).val :=
  bcTwoLeafBasedFold p R 0 * (bcTwoLeafBasedFold p R 1 * bcTwoLeafBasedFold p R 2)

private def bcTwoLeafExponent (p : ℝ × ℝ) (R : FiniteRealization (actualBCTwoLeafTree p))
    (i : Fin 3) : Deck (actualBCTwoLeafCofinite p R).val →* Multiplicative ℤ :=
  (FreeGroup.lift fun j : Fin 3 => Multiplicative.ofAdd (if j = i then 1 else 0)).comp
    (bcTwoLeafWordEquiv p R).symm.toMonoidHom

private theorem bc_two_leaf_exponent_readout (p : ℝ × ℝ)
    (R : FiniteRealization (actualBCTwoLeafTree p)) (i j : Fin 3) :
    Multiplicative.toAdd (bcTwoLeafExponent p R i (bcTwoLeafBasedFold p R j)) =
      if j = i then 1 else 0 := by
  unfold bcTwoLeafBasedFold
  rw [←bc_two_leaf_word_equiv_fold]
  simp only [bcTwoLeafExponent,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply,FreeGroup.lift_apply_of]
  rfl

private theorem bc_two_leaf_exponent_origin (p : ℝ × ℝ)
    (R : FiniteRealization (actualBCTwoLeafTree p)) (i : Fin 3) :
    Multiplicative.toAdd (bcTwoLeafExponent p R i (bcTwoLeafOriginWord p R)) = 1 := by
  simp only [bcTwoLeafOriginWord,map_mul,toAdd_mul,bc_two_leaf_exponent_readout]
  fin_cases i <;> decide

private theorem bc_two_leaf_peripheral_leaf (p : ℝ × ℝ)
    (R : FiniteRealization (actualBCTwoLeafTree p)) (i : Fin 4) (hi : i.val < 3) :
    ∃ j : Fin 3, R.cusps.peripheral.generator i = bcTwoLeafBasedFold p R j := by
  let k : Fin ((actualBCTwoLeafTree p).1.numLeaves + 1) := ⟨i.val,hi⟩
  let e := bcTwoLeafFoldEquiv p
  refine ⟨e.symm (R.leafLabels k),?_⟩
  have he : bcTwoLeafFoldIndex p (e.symm (R.leafLabels k)) = R.leafLabels k :=
    e.apply_symm_apply _
  have h := R.leaf_generator k
  change (R.cusps.peripheral.generator i : PSL2) =
    foldGenerator R.geometry.atlas (R.leafLabels k).val at h
  apply Subtype.ext
  change (R.cusps.peripheral.generator i : PSL2) =
    foldGenerator R.geometry.atlas (bcTwoLeafFoldIndex p (e.symm (R.leafLabels k))).val
  rwa [he]

private theorem bc_two_leaf_based_fold_is_label (p : ℝ × ℝ)
    (R : FiniteRealization (actualBCTwoLeafTree p)) (j : Fin 3) :
    ∃ i : Fin 4, R.cusps.peripheral.generator i = bcTwoLeafBasedFold p R j := by
  let k := R.leafLabels.symm (bcTwoLeafFoldIndex p j)
  let i : Fin 4 := ⟨k.val,lt_trans k.isLt (by decide : 3 < 4)⟩
  have h := R.leaf_generator k
  change (R.cusps.peripheral.generator i : PSL2) =
    foldGenerator R.geometry.atlas (R.leafLabels k).val at h
  rw [show R.leafLabels k = bcTwoLeafFoldIndex p j from R.leafLabels.apply_symm_apply _] at h
  change (R.cusps.peripheral.generator i : PSL2) = (bcTwoLeafBasedFold p R j : PSL2) at h
  exact ⟨i,Subtype.ext h⟩

private theorem bc_two_leaf_origin_word_parabolic (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p)) :
    IsParabolicPSL (bcTwoLeafOriginWord p R : PSL2) := by
  obtain ⟨h₀,A,hA,hTr⟩ :=
    actual_bc_two_leaf_root_child_product_parabolic p hp R.geometry.atlas
  exact primitive_trace_two_parabolic h₀ A hA (by rw [hTr]; norm_num)

private theorem bc_two_leaf_exponent_of_conjugate_power (p : ℝ × ℝ)
    (R : FiniteRealization (actualBCTwoLeafTree p)) (i : Fin 3)
    {a b c : Deck (actualBCTwoLeafCofinite p R).val} {n : ℤ}
    (h : a = c * b ^ n * c⁻¹) :
    Multiplicative.toAdd (bcTwoLeafExponent p R i a) =
      Multiplicative.toAdd (bcTwoLeafExponent p R i b) * n := by
  simp only [h,map_mul,map_zpow,map_inv,toAdd_mul,Int.toAdd_zpow,toAdd_inv]
  ring

/-- The original based root–left–right word is a primitive generator of
the labelled origin cusp, up to conjugacy and inversion. -/
theorem actual_bc_two_leaf_origin_word_peripheral (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    pslConjugateOrInverse (R.cusps.peripheral.generator (3 : Fin 4)) (bcTwoLeafOriginWord p R) := by
  obtain ⟨i,c,n,_,he⟩ := (R.cusps.peripheral.complete _).mp
    (bc_two_leaf_origin_word_parabolic p hp R)
  have hi : i = (3 : Fin 4) := by
    by_contra h
    have hi' : i.val < 3 := by
      have ht : i.val < 4 := i.isLt
      by_contra hh
      apply h
      apply Fin.ext
      change i.val = 3
      omega
    obtain ⟨j,hj⟩ := bc_two_leaf_peripheral_leaf p R i hi'
    have hk : ∃ k : Fin 3, j ≠ k := by
      fin_cases j
      · exact ⟨1,by decide⟩
      · exact ⟨2,by decide⟩
      · exact ⟨0,by decide⟩
    obtain ⟨k,hk⟩ := hk
    have hh := bc_two_leaf_exponent_of_conjugate_power p R k he
    rw [bc_two_leaf_exponent_origin,hj,bc_two_leaf_exponent_readout,ite_eq_right hk,zero_mul] at hh
    exact one_ne_zero hh
  subst i
  have hChar := bc_two_leaf_exponent_of_conjugate_power p R 0 he
  rw [bc_two_leaf_exponent_origin] at hChar
  have hn : n * Multiplicative.toAdd (bcTwoLeafExponent p R 0
      (R.cusps.peripheral.generator 3)) = 1 :=
    (mul_comm _ _).trans hChar.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hn with rfl | rfl
  · exact ⟨c,Or.inl (by simpa only [zpow_one] using he)⟩
  · exact ⟨c,Or.inr (by simpa only [zpow_neg_one] using he)⟩

/-- The common fold marking matches every literal peripheral label with
one of the original labels at the new angle point. -/
theorem actual_bc_two_leaf_deck_change_peripheral (p q : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (hq : q ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : FiniteRealization (actualBCTwoLeafTree q)) (i : Fin 4) :
    ∃ j : Fin 4, pslConjugateOrInverse
      (bcTwoLeafDeckChange p q R S (R.cusps.peripheral.generator i))
      (S.cusps.peripheral.generator j) := by
  by_cases hi : i.val < 3
  · obtain ⟨k,hk⟩ := bc_two_leaf_peripheral_leaf p R i hi
    obtain ⟨j,hj⟩ := bc_two_leaf_based_fold_is_label q S k
    refine ⟨j,?_⟩
    rw [hk,hj]
    have he := bc_two_leaf_deck_change_fold p q R S k
    change bcTwoLeafDeckChange p q R S (bcTwoLeafBasedFold p R k) =
      bcTwoLeafBasedFold q S k at he
    rw [he]
    exact ⟨1,Or.inl (by simp)⟩
  · have hi' : i = (3 : Fin 4) := by
      have ht : i.val < 4 := i.isLt
      apply Fin.ext
      change i.val = 3
      omega
    subst i
    let e := bcTwoLeafDeckChange p q R S
    have hMap (k : Fin 3) : e (bcTwoLeafBasedFold p R k) = bcTwoLeafBasedFold q S k :=
      bc_two_leaf_deck_change_fold p q R S k
    have he : e (bcTwoLeafOriginWord p R) = bcTwoLeafOriginWord q S := by
      simp only [bcTwoLeafOriginWord,map_mul,hMap]
    have h := pslConjugateOrInverse_map e (actual_bc_two_leaf_origin_word_peripheral p hp R)
    rw [he] at h
    exact ⟨3,pslConjugate_trans h
      (pslConjugate_symm (actual_bc_two_leaf_origin_word_peripheral q hq S))⟩

private theorem bc_two_leaf_deck_change_parabolic_forward (p q : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (hq : q ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : FiniteRealization (actualBCTwoLeafTree q)) (a : Deck (actualBCTwoLeafCofinite p R).val)
    (ha : IsParabolicPSL (a : PSL2)) :
    IsParabolicPSL (bcTwoLeafDeckChange p q R S a : PSL2) := by
  let e := bcTwoLeafDeckChange p q R S
  obtain ⟨i,h⟩ := (R.cusps.peripheral.complete a).mp ha
  obtain ⟨j,hj⟩ := actual_bc_two_leaf_deck_change_peripheral p q hp hq R S i
  have hMap := (powerClass_equiv e (R.cusps.peripheral.generator i) a).mpr h
  exact (S.cusps.peripheral.complete _).mpr
    ⟨j,(powerClass_of_conjugateOrInverse _ _ _ hj).mpr hMap⟩

/-- The varying actual deck equivalence preserves the complete parabolic
condition on every original based word. -/
theorem actual_bc_two_leaf_deck_change_parabolic (p q : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (hq : q ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : FiniteRealization (actualBCTwoLeafTree q)) (a : Deck (actualBCTwoLeafCofinite p R).val) :
    IsParabolicPSL (bcTwoLeafDeckChange p q R S a : PSL2) ↔ IsParabolicPSL (a : PSL2) := by
  refine ⟨fun h => ?_,bc_two_leaf_deck_change_parabolic_forward p q hp hq R S a⟩
  let e := bcTwoLeafDeckChange p q R S
  have h' := bc_two_leaf_deck_change_parabolic_forward q p hq hp S R (e a) h
  change IsParabolicPSL (e.symm (e a) : PSL2) at h'
  rwa [MulEquiv.symm_apply_apply] at h'

/-- The normalized root cusp keeps its identical physical PSL matrix
throughout the original two-leaf cell. -/
theorem actual_bc_two_leaf_deck_change_root (p q : ℝ × ℝ)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : FiniteRealization (actualBCTwoLeafTree q)) :
    (bcTwoLeafDeckChange p q R S (R.cusps.peripheral.generator 0) : PSL2) =
      (R.cusps.peripheral.generator 0 : PSL2) := by
  have hRoot : R.cusps.peripheral.generator (0 : Fin 4) = bcTwoLeafBasedFold p R 0 := by
    apply Subtype.ext
    have h := R.leaf_generator 0
    rw [R.rootLabel] at h
    exact h
  rw [hRoot]
  have hMap : bcTwoLeafDeckChange p q R S (bcTwoLeafBasedFold p R 0) =
      bcTwoLeafBasedFold q S 0 := bc_two_leaf_deck_change_fold p q R S 0
  rw [hMap]
  change foldGenerator S.geometry.atlas (rootVertex _) =
    foldGenerator R.geometry.atlas (rootVertex _)
  rw [foldGenerator,foldGenerator,S.geometry.atlas.root_chart,R.geometry.atlas.root_chart]

end WP.V5.Brownian.BC.FiniteForestGeometry
