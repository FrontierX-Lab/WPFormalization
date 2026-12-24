import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceTripleReordering
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceMeridianCover
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.CofiniteParabolicPair
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.MarkedTraceAssembly
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Int.Units

/-! The original oriented meridians determine the full based peripheral triple. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Spectral.Classical WP.Geometry.HyperbolicModel.Axial

local notation "q" => QuotientGroup.mk' (Subgroup.center SL(2,ℝ))

private abbrev OrientedLabel {G : Type*} [Group G] (x y : G) : Prop :=
  ∃ d : G, x = d * y * d⁻¹ ∨ x = d * y⁻¹ * d⁻¹

private theorem OrientedLabel.inv {G : Type*} [Group G] {x y : G}
    (h : OrientedLabel x y) : OrientedLabel x⁻¹ y := by
  obtain ⟨d,h | h⟩ := h
  · exact ⟨d,Or.inr (by rw [h]; group)⟩
  · exact ⟨d,Or.inl (by rw [h]; group)⟩

private theorem OrientedLabel.character {G : Type*} [Group G] {x y : G}
    (h : OrientedLabel x y) (m : G →* Multiplicative ℤ) :
    (m x).toAdd = (m y).toAdd ∨ (m x).toAdd = -(m y).toAdd := by
  obtain ⟨d,h | h⟩ := h
  · left
    rw [h, map_mul m, map_mul m, map_inv m]
    change (m d).toAdd + (m y).toAdd + -(m d).toAdd = (m y).toAdd
    omega
  · right
    rw [h, map_mul m, map_mul m, map_inv m, map_inv m]
    change (m d).toAdd + -(m y).toAdd + -(m d).toAdd = -(m y).toAdd
    omega

private theorem trace_abs_two_isParabolic {p : PSL2} (hp : p ≠ 1) (A : SL(2, ℝ))
    (hA : q A = p) (ht : |Matrix.trace A.val| = 2) : IsParabolicPSL p := by
  refine ⟨A,hA,?_,?_⟩
  · rintro ⟨r,hr⟩
    have hd := congrArg Matrix.det hr
    rw [A.property] at hd
    have hr2 : r^2=1 := by simpa [Matrix.det_fin_two,Matrix.scalar] using hd
    have hc : A∈Subgroup.center SL(2,ℝ) := Matrix.SpecialLinearGroup.mem_center_iff.mpr
      ⟨r,by simpa using hr2,hr⟩
    exact hp (hA.symm.trans ((QuotientGroup.eq_one_iff A).mpr hc))
  · rw [Matrix.discr_fin_two,A.property]
    have hsq := congrArg (fun x : ℝ => x^2) ht
    rw [sq_abs] at hsq
    nlinarith

set_option maxHeartbeats 1000000 in
-- The actual matrix trace and cusp label comparisons require additional reduction.
/-- The inverses and product of the two original meridians read the
remaining peripheral label before any reordering of the three ends. -/
theorem reference_original_product_from_labelled_meridians
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (E : FundamentalGroup PantsInterior pantsInteriorBasepoint ≃* Deck R.val)
    (i j : Fin 3)
    (ha : OrientedLabel (E pantsInteriorLeftMeridian) (P.generator i))
    (hb : OrientedLabel (E pantsInteriorRightMeridian) (P.generator j)) :
    ∃ (b' : Deck R.val),
      (b' = E pantsInteriorRightMeridian ∨ b' = (E pantsInteriorRightMeridian)⁻¹) ∧
      ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧
        OrientedLabel ((E pantsInteriorLeftMeridian * b')⁻¹) (P.generator k) := by
  let a := E pantsInteriorLeftMeridian
  let b := E pantsInteriorRightMeridian
  obtain ⟨hGen,hNon⟩ := reference_meridians_generate_noncommute E
  obtain ⟨A,hA,htA⟩ := exists_trace_two_labelled_lift P i _ ha
  obtain ⟨B,hB,htB⟩ := exists_trace_two_labelled_lift P j _ hb
  have hOrient : ∃ (b' : Deck R.val) (B' : SL(2,ℝ)),
      (b'=b ∨ b'=b⁻¹) ∧ q B' = (b' : PSL2) ∧ Matrix.trace (A*B').val = -2 := by
    rcases cofinite_pair_has_parabolic_product R a b hGen hNon A B hA hB htA htB with h | h
    · exact ⟨b,B,Or.inl rfl,hB,h⟩
    · exact ⟨b⁻¹,B⁻¹,Or.inr rfl,by rw [map_inv,hB]; rfl,h⟩
  obtain ⟨b',B',hb',hB',ht⟩ := hOrient
  let c := (a*b')⁻¹
  obtain ⟨l,hlA,hlB⟩ := exists_pantsInterior_hom_on_meridians
    (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ)
  obtain ⟨r,hrA,hrB⟩ := exists_pantsInterior_hom_on_meridians
    (1 : Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ))
  let m := l.comp E.symm.toMonoidHom
  let n := r.comp E.symm.toMonoidHom
  have hma : m a = Multiplicative.ofAdd 1 := by simpa [m,a] using hlA
  have hmb : m b = 1 := by simpa [m,b] using hlB
  have hna : n a = 1 := by simpa [n,a] using hrA
  have hnb : n b = Multiplicative.ofAdd 1 := by simpa [n,b] using hrB
  have hmb' : m b' = 1 := by rcases hb' with h | h <;> simp [h,hmb]
  have hmc : (m c).toAdd = -1 := by simp [c,hma,hmb']
  have hnc : (n c).toAdd ≠ 0 := by
    rcases hb' with h | h <;> simp [c,h,hna,hnb]
  have hcn : (c : PSL2) ≠ 1 := by
    intro h
    have hc : c = 1 := Subtype.ext h
    simp [hc] at hmc
  have hC : q (A*B')⁻¹ = (c : PSL2) := by
    rw [map_inv,map_mul,hA,hB']
    rfl
  have hP : IsParabolicPSL (c : PSL2) :=
    trace_abs_two_isParabolic hcn _ hC (by rw [Uniqueness.trace_inv,ht]; norm_num)
  obtain ⟨k,d,z,_,hd⟩ := (P.complete c).mp hP
  have hPower : (m c).toAdd = (m (P.generator k)).toAdd * z := by
    rw [hd,map_mul m,map_mul m,map_inv m,map_zpow m]
    change (m d).toAdd + ((m (P.generator k)) ^ z).toAdd + -(m d).toAdd =
      (m (P.generator k)).toAdd * z
    rw [Int.toAdd_zpow]
    omega
  have hz : z = 1 ∨ z = -1 := by
    have hu : IsUnit ((m (P.generator k)).toAdd * z) := by
      rw [← hPower,hmc]
      simp
    exact Int.isUnit_eq_one_or (IsUnit.mul_iff.mp hu).2
  have hcLabel : OrientedLabel c (P.generator k) := by
    refine ⟨d,?_⟩
    rcases hz with h | h
    · exact Or.inl (by simpa [h] using hd)
    · exact Or.inr (by simpa [h] using hd)
  have hik : i ≠ k := by
    intro he
    have hZero := OrientedLabel.character ha n
    rw [show (n a).toAdd = 0 by simp [hna]] at hZero
    have hGi : (n (P.generator i)).toAdd = 0 := by omega
    have hEq := hcLabel.character n
    rw [← he,hGi] at hEq
    exact hnc (by omega)
  have hjk : j ≠ k := by
    intro he
    have hZero := OrientedLabel.character hb m
    rw [show (m b).toAdd = 0 by simp [hmb]] at hZero
    have hGj : (m (P.generator j)).toAdd = 0 := by omega
    have hEq := hcLabel.character m
    rw [← he,hGj,hmc] at hEq
    omega
  exact ⟨b', hb', k, hik, hjk, hcLabel⟩

/-- The actual first two labelled based meridians determine a third primitive
peripheral class, and the three can be put in the original physical label order. -/
theorem reference_triple_from_labelled_meridians
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (E : FundamentalGroup PantsInterior pantsInteriorBasepoint ≃* Deck R.val)
    (i j : Fin 3) (hij : i ≠ j)
    (ha : OrientedLabel (E pantsInteriorLeftMeridian) (P.generator i))
    (hb : OrientedLabel (E pantsInteriorRightMeridian) (P.generator j)) :
    ∃ x : Fin 3 → Deck R.val, Subgroup.closure {x 0,x 1} = ⊤ ∧ x 0*x 1*x 2 = 1 ∧
      (∀ k, OrientedLabel (x k) (P.generator k)) ∧ ¬Commute (x 0) (x 1) := by
  let a := E pantsInteriorLeftMeridian
  let b := E pantsInteriorRightMeridian
  obtain ⟨hGen,hNon⟩ := reference_meridians_generate_noncommute E
  obtain ⟨b',hb',k,hik,hjk,hcLabel⟩ :=
    reference_original_product_from_labelled_meridians R P E i j ha hb
  let c := (a*b')⁻¹
  obtain ⟨x,hprod,hxa,hxb,hxc⟩ := reorder_peripheral_triple i j k hij hik hjk a b' c (by
    change a*b'*(a*b')⁻¹ = 1
    exact mul_inv_cancel _)
  have hxb₀ : x j = b ∨ x j = b⁻¹ := by
    rcases hb' with h | h <;> simpa [h,or_comm] using hxb
  have hGenX := generated_pair_of_reordered_triple hGen x hprod hxa hxb₀
  refine ⟨x,hGenX,hprod,?_,generated_pair_noncommute_of_noncommuting hGenX hNon⟩
  have ht' : OrientedLabel b' (P.generator j) := by
    rcases hb' with h | h
    · exact h.symm ▸ hb
    · exact h.symm ▸ hb.inv
  intro t
  have h := show t=i ∨ t=j ∨ t=k by omega
  rcases h with rfl | rfl | rfl
  · rcases hxa with h | h
    · exact h.symm ▸ ha
    · exact h.symm ▸ ha.inv
  · rcases hxb with h | h
    · exact h.symm ▸ ht'
    · exact h.symm ▸ ht'.inv
  · rcases hxc with h | h
    · exact h.symm ▸ hcLabel
    · exact h.symm ▸ hcLabel.inv

end WP.V5.Local.BorderedWP.TraceCoordinates
