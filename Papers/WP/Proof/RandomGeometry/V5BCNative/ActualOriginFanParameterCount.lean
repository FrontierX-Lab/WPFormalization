import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFiniteQuotientFans
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.NatCard

/-! The intrinsic angle/width dimension follows directly from the original
number of physical triangles and the local fan valences. -/

noncomputable section
set_option autoImplicit false
open Set
open WP.Geometry.HyperbolicGaussBonnet
open scoped BigOperators MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

/-- The adjacent pairs of a finite linearly ordered physical contact set
are exactly the gaps of its increasing enumeration. -/
theorem actual_origin_adjacent_pairs_card (E : Set ℝ) (hE : E.Finite) :
    Nat.card {ab : ℝ × ℝ // AdjacentKleinFanPair E ab.1 ab.2} = Nat.card E - 1 := by
  classical
  let _ : Finite E := hE.to_subtype
  let _ : Fintype E := Fintype.ofFinite E
  let k := Fintype.card E
  let e : Fin k ≃o E := Fintype.orderIsoFinOfCardEq E rfl
  let l (i : Fin (k-1)) : Fin k := ⟨i,by have h := i.isLt; omega⟩
  let r (i : Fin (k-1)) : Fin k := ⟨i.val+1,by have h := i.isLt; omega⟩
  have hlt {x y : Fin k} : (e x : ℝ) < (e y : ℝ) ↔ x < y := e.lt_iff_lt
  let I (i : Fin (k-1)) : {ab : ℝ × ℝ // AdjacentKleinFanPair E ab.1 ab.2} :=
    ⟨(e (l i), e (r i)), (e _).property, (e _).property, hlt.mpr (by simp [l,r]), by
      intro u hu ⟨ha,hb⟩
      let j := e.symm ⟨u,hu⟩
      have hA : l i < j := hlt.mp (by simpa [j] using ha)
      have hB : j < r i := hlt.mp (by simpa [j] using hb)
      change i.val < j.val at hA
      change j.val < i.val + 1 at hB
      omega⟩
  have hBij : Function.Bijective I := by
    constructor
    · intro x y hxy
      have he : (e (l x) : ℝ) = (e (l y) : ℝ) := congrArg (fun ab => ab.val.1) hxy
      have he' : l x = l y := e.injective (Subtype.ext he)
      exact Fin.ext (congrArg (fun z : Fin k => z.val) he')
    · intro u
      rcases u with ⟨⟨a,b⟩,⟨ha,hb,hab,hAdj⟩⟩
      let x := e.symm ⟨a,ha⟩
      let y := e.symm ⟨b,hb⟩
      have hxy : x.val < y.val := hlt.mp (by simpa [x,y] using hab)
      have he : x.val + 1 = y.val := by
        by_contra hNe
        let z : Fin k := ⟨x.val+1,by have h := y.isLt; omega⟩
        have hA : x < z := by change x.val < x.val+1; omega
        have hB : z < y := by change x.val+1 < y.val; omega
        apply hAdj (e z) (e z).property
        exact ⟨by simpa [x] using hlt.mpr hA,by simpa [y] using hlt.mpr hB⟩
      let i : Fin (k-1) := ⟨x.val,by have h := y.isLt; omega⟩
      have hL : l i = x := Fin.ext rfl
      have hR : r i = y := Fin.ext he
      refine ⟨i,Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (e (l i) : ℝ) = a
        simp [hL,x]
      · change (e (r i) : ℝ) = b
        simp [hR,y]
  rw [Nat.card_congr (Equiv.ofBijective I hBij).symm,Nat.card_fin,Nat.card_eq_fintype_card]

/-- The original triangle count suffices for the intrinsic angle/width
parameter bound. Each excess contact or retained period loses a dimension. -/
theorem actual_origin_fan_parameter_count {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d : ι → ℕ) (m : κ → ℕ) (hd : ∀ i, 3 ≤ d i) (hm : ∀ j, 1 ≤ m j)
    (hTriangles : (∑ i, (d i - 2)) + (∑ j, m j) + 2 = 2 * Fintype.card κ) :
    let parameters := (∑ i, (d i - 1)) + (∑ j, (m j - 1))
    let excess := (∑ i, (d i - 3)) + (∑ j, (m j - 1))
    Fintype.card ι + 2 ≤ Fintype.card κ ∧
      parameters + excess + 4 = 2 * Fintype.card κ ∧
      (((∃ i, 3 < d i) ∨ (∃ j, 1 < m j)) → parameters < 2 * Fintype.card κ - 4) := by
  classical
  intro parameters excess
  have hPos₁ : (∑ i, (d i - 1)) = (∑ i, (d i - 2)) + Fintype.card ι := by
    rw [show Fintype.card ι = ∑ _ : ι, (1 : ℕ) by simp,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := hd i
    omega
  have hPos₂ : (∑ i, (d i - 2)) = (∑ i, (d i - 3)) + Fintype.card ι := by
    rw [show Fintype.card ι = ∑ _ : ι, (1 : ℕ) by simp,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := hd i
    omega
  have hNull : (∑ j, m j) = (∑ j, (m j - 1)) + Fintype.card κ := by
    rw [show Fintype.card κ = ∑ _ : κ, (1 : ℕ) by simp,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have := hm j
    omega
  have hEx : excess + Fintype.card ι + 2 = Fintype.card κ := by
    dsimp only [excess]
    omega
  have hPa : parameters + Fintype.card κ + 2 = 2 * Fintype.card κ + Fintype.card ι := by
    dsimp only [parameters]
    omega
  refine ⟨by omega,by omega,?_⟩
  intro h
  have hStrict : 0 < excess := by
    rcases h with ⟨i,hi⟩ | ⟨j,hj⟩
    · have hLe : d i - 3 ≤ ∑ k, (d k - 3) :=
        Finset.single_le_sum (fun k _ => Nat.zero_le (d k - 3)) (Finset.mem_univ i)
      dsimp only [excess]
      omega
    · have hLe : m j - 1 ≤ ∑ k, (m k - 1) :=
        Finset.single_le_sum (fun k _ => Nat.zero_le (m k - 1)) (Finset.mem_univ j)
      dsimp only [excess]
      omega
  omega

/-- All the physical neighboring corners occur in the positive fan, so its
actual triangle count is the number of original ideal contacts minus two. -/
theorem actual_origin_positive_fan_pairs_card (Q : SL(2, ℝ)) (C : Set ℂ) (hC : C.Finite)
    (hUnit : ∀ u ∈ C, ‖u‖ = 1)
    (hv : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I ∈ C) :
    Nat.card ↥(actualOriginPositiveFanPairs Q C) = Nat.card C - 2 := by
  classical
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
  let v := K Complex.I
  let E := actualOriginPositiveFanAbscissas Q C
  have hE : E.Finite := ((hC.image _).subset sdiff_subset).image _
  have he : actualOriginPositiveFanPairs Q C = {ab | AdjacentKleinFanPair E ab.1 ab.2} := by
    ext ab
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h,(actual_origin_positive_fan_abscissa_mem_iff Q C hUnit _).mp h.1,
        (actual_origin_positive_fan_abscissa_mem_iff Q C hUnit _).mp h.2.1,hv⟩
  obtain ⟨e⟩ := actual_origin_positive_fan_abscissas_equiv_other_corners Q C hUnit
  let v' : ↥C := ⟨v,hv⟩
  let f : ↥(C \ {v}) ≃ {u : ↥C // u ≠ v'} :=
    { toFun := fun u => ⟨⟨u,u.property.1⟩,fun he => u.property.2 (congrArg Subtype.val he)⟩
      invFun := fun u => ⟨u.1,u.1.property,fun h => u.property (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Finite ↥(C \ {v}) := (hC.subset sdiff_subset).to_subtype
  have h := Nat.card_congr ((Equiv.optionCongr f).trans (Equiv.optionSubtypeNe v'))
  rw [Finite.card_option] at h
  rw [he]
  change Nat.card {ab : ℝ × ℝ // AdjacentKleinFanPair E ab.1 ab.2} = Nat.card C - 2
  rw [actual_origin_adjacent_pairs_card E hE,show Nat.card E = Nat.card ↥(C \ {v}) from
    Nat.card_congr e]
  omega

end WP.V5.Brownian.BC
