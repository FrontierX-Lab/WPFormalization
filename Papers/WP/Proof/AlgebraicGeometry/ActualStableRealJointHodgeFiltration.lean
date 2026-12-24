import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSlots

/-! The filtration by the number of holomorphic differentials in a
complex-valued real exterior product. -/

noncomputable section
set_option autoImplicit false

open Matrix ExteriorAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n k : ℕ}

/-- Elements with at least n holomorphic factors. -/
def filtration (n : ℕ) : Submodule ℂ (ComplexForms V) :=
  ⊤ * (⋀[ℂ]^n (V →L[ℂ] ℂ)).map holMap.toLinearMap

theorem filtration_factor (u : ComplexForms V) {a : Forms V}
    (ha : a ∈ ⋀[ℂ]^n (V →L[ℂ] ℂ)) : u * holMap a ∈ filtration n :=
  Submodule.mul_mem_mul Submodule.mem_top (Submodule.mem_map_of_mem ha)

theorem filtration_hol {a : Forms V} (ha : a ∈ ⋀[ℂ]^n (V →L[ℂ] ℂ)) :
    holMap a ∈ filtration n := by
  simpa only [one_mul] using filtration_factor 1 ha

theorem filtration_zero (u : ComplexForms V) : u ∈ filtration 0 := by
  have h : (1 : Forms V) ∈ ⋀[ℂ]^0 (V →L[ℂ] ℂ) := by
    rw [exteriorPower, pow_zero]
    exact Submodule.one_le.mp le_rfl
  simpa only [map_one, mul_one] using filtration_factor u h

private theorem move_one (u : ComplexForms V) (b : V →L[ℝ] ℂ) {a : Forms V}
    (ha : a ∈ ⋀[ℂ]^n (V →L[ℂ] ℂ)) : u * holMap a * ι ℂ b ∈ filtration n := by
  rw [← ιMulti_span_fixedDegree] at ha
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    have ht := filtration_factor (u * ι ℂ b)
      (show ιMulti ℂ n a ∈ ⋀[ℂ]^n (V →L[ℂ] ℂ) from ιMulti_range ℂ n ⟨a,rfl⟩)
    rw [holMap, ExteriorAlgebra.map_apply_ιMulti, mul_assoc] at ht ⊢
    rw [ι_mul_ιMulti_anticomm, mul_smul_comm] at ht
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ n) with hs|hs
    · simpa only [hs, one_smul] using ht
    rw [hs, Units.neg_smul, one_smul] at ht
    exact (Submodule.neg_mem_iff _).mp ht
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add, mul_add, add_mul]
    exact Submodule.add_mem _ h₁ h₂
  | smul _ _ _ h =>
    rw [map_smul, mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ h

theorem filtration_right {u : ComplexForms V} (hu : u ∈ filtration n) (v : ComplexForms V) :
    u * v ∈ filtration n := by
  induction v using ExteriorAlgebra.induction generalizing u with
  | algebraMap r =>
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hu
  | ι b =>
    refine Submodule.mul_induction_on hu ?_ ?_
    · intro t _ s hs
      obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hs
      exact move_one t b ha
    intro t s ht hs
    rw [add_mul]
    exact Submodule.add_mem _ ht hs
  | mul v w hv hw =>
    rw [← mul_assoc]
    exact hw (hv hu)
  | add v w hv hw =>
    rw [mul_add]
    exact Submodule.add_mem _ (hv hu) (hw hu)

private theorem hol_more {u : ComplexForms V} (hu : u ∈ filtration n) {b : Forms V}
    (hb : b ∈ ⋀[ℂ]^k (V →L[ℂ] ℂ)) : u * holMap b ∈ filtration (n + k) := by
  refine Submodule.mul_induction_on hu ?_ ?_
  · intro t _ s hs
    obtain ⟨a,ha,rfl⟩ := Submodule.mem_map.mp hs
    change t * holMap a * holMap b ∈ _
    rw [mul_assoc, ← map_mul]
    apply filtration_factor
    rw [exteriorPower, pow_add]
    exact Submodule.mul_mem_mul ha hb
  intro t s ht hs
  rw [add_mul]
  exact Submodule.add_mem _ ht hs

theorem filtration_mul {u v : ComplexForms V} (hu : u ∈ filtration n)
    (hv : v ∈ filtration k) : u * v ∈ filtration (n + k) := by
  refine Submodule.mul_induction_on hv ?_ ?_
  · intro t _ s hs
    obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.mp hs
    rw [← mul_assoc]
    exact hol_more (filtration_right hu t) hb
  intro t s ht hs
  rw [mul_add]
  exact Submodule.add_mem _ ht hs

theorem filtration_succ {v : ComplexForms V} (hv : v ∈ filtration (n + 1)) :
    v ∈ filtration n := by
  refine Submodule.mul_induction_on hv ?_ ?_
  · intro t _ s hs
    obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.mp hs
    change t * holMap b ∈ _
    rw [exteriorPower, pow_succ] at hb
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro p hp q _
      rw [map_mul, ← mul_assoc]
      exact filtration_right (filtration_factor t hp) _
    intro p q hp hq
    rw [map_add, mul_add]
    exact Submodule.add_mem _ hp hq
  exact fun _ _ => Submodule.add_mem _

theorem filtration_vanish [FiniteDimensional ℂ V] (hd : Module.finrank ℂ V < n)
    {u : ComplexForms V} (hu : u ∈ filtration n) : u = 0 := by
  have ht : Module.finrank ℂ (⋀[ℂ]^n (V →L[ℂ] ℂ)) = 0 := by
    let e : (V →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (V →L[ℂ] ℂ) := LinearMap.toContinuousLinearMap
    rw [exteriorPower.finrank_eq, ← e.finrank_eq, Module.finrank_linearMap ℂ ℂ,
      Module.finrank_self, mul_one, Nat.choose_eq_zero_of_lt hd]
  have h := Module.finrank_zero_iff.mp ht
  refine Submodule.mul_induction_on hu ?_ ?_
  · intro t _ s hs
    obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.mp hs
    have he : b = 0 := congrArg Subtype.val (h.elim ⟨b,hb⟩ 0)
    rw [he, map_zero, mul_zero]
  exact fun _ _ hx hy => by rw [hx, hy, add_zero]

theorem filtration_slot (w : V →L[ℝ] ℝ) (B : Mat V)
    (hB : ∀ i j, B i j ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ)) (i j : Fin 4) :
    slot w B i j ∈ filtration 1 :=
  filtration_factor (ι ℂ (Complex.ofRealCLM.comp w)) (hB i j)

theorem filtration_slots {I : Type} (s : Finset I) (w : I → V →L[ℝ] ℝ) (B : I → Mat V)
    (hB : ∀ t ∈ s, ∀ i j, B t i j ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ)) (i j : Fin 4) :
    (∑ t ∈ s, slot (w t) (B t)) i j ∈ filtration 1 := by
  rw [Matrix.sum_apply]
  exact Submodule.sum_mem _ fun t ht => filtration_slot _ _ (hB t ht) i j

private theorem matrix_filtration {A B : RealMat V} (ha : ∀ i j, A i j ∈ filtration n)
    (hb : ∀ i j, B i j ∈ filtration k) (i j : Fin 4) :
    (A * B) i j ∈ filtration (n + k) := by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun r _ => filtration_mul (ha i r) (hb r j)

private theorem power_filtration {A : RealMat V} (ha : ∀ i j, A i j ∈ filtration 1)
    (n : ℕ) (i j : Fin 4) : (A ^ n) i j ∈ filtration n := by
  induction n generalizing i j with
  | zero => exact filtration_zero _
  | succ n ih =>
    rw [pow_succ]
    exact matrix_filtration ih ha i j

/-- Terms involving at least one pure holomorphic two-form acquire an extra
holomorphic factor, with the order of the matrix factors unchanged. -/
theorem difference_filtration {M B : RealMat V} (hM : ∀ i j, M i j ∈ filtration 1)
    (hB : ∀ i j, B i j ∈ filtration 2) (n : ℕ) (i j : Fin 4) :
    ((M + B) ^ n - M ^ n) i j ∈ filtration (n + 1) := by
  have hp (r s) : (M + B) r s ∈ filtration 1 :=
    Submodule.add_mem _ (hM r s) (filtration_succ (hB r s))
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_add, add_sub_right_comm, ← sub_mul, Matrix.add_apply]
    exact Submodule.add_mem _ (matrix_filtration ih hM i j)
      (matrix_filtration (power_filtration hp n) hB i j)

variable [FiniteDimensional ℂ V]

theorem power_add_hol (hd : Module.finrank ℂ V ≤ n)
    (M : RealMat V) (hM : ∀ i j, M i j ∈ filtration 1)
    (H : Mat V) (hH : ∀ i j, H i j ∈ ⋀[ℂ]^2 (V →L[ℂ] ℂ)) :
    (M + H.map holMap) ^ n = M ^ n := by
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  exact filtration_vanish (Nat.lt_succ_of_le hd)
    (difference_filtration (B := H.map holMap) hM (fun r s => filtration_hol (hH r s)) n i j)

theorem ninth_add_hol (hd : Module.finrank ℂ V ≤ 9)
    (M : RealMat V) (hM : ∀ i j, M i j ∈ filtration 1)
    (H : Mat V) (hH : ∀ i j, H i j ∈ ⋀[ℂ]^2 (V →L[ℂ] ℂ)) :
    (M + H.map holMap) ^ 9 = M ^ 9 :=
  power_add_hol hd M hM H hH

theorem ninth_neg_add_hol (hd : Module.finrank ℂ V ≤ 9)
    (M : RealMat V) (hM : ∀ i j, M i j ∈ filtration 1)
    (H : Mat V) (hH : ∀ i j, H i j ∈ ⋀[ℂ]^2 (V →L[ℂ] ℂ)) :
    (-M + H.map holMap) ^ 9 = -(M ^ 9) := by
  rw [ninth_add_hol hd (-M) (fun i j => Submodule.neg_mem _ (hM i j)) H hH]
  exact (show Odd 9 from ⟨4,rfl⟩).neg_pow M

theorem trace_ninth_neg_slots (hd : Module.finrank ℂ V ≤ 9)
    {I : Type} (s : Finset I) (w : I → V →L[ℝ] ℝ) (B : I → Mat V)
    (hB : ∀ t ∈ s, ∀ i j, B t i j ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ))
    (H : Mat V) (hH : ∀ i j, H i j ∈ ⋀[ℂ]^2 (V →L[ℂ] ℂ)) :
    ((-(∑ t ∈ s, slot (w t) (B t)) + H.map holMap) ^ 9).trace =
      -((∑ t ∈ s, slot (w t) (B t)) ^ 9).trace := by
  rw [ninth_neg_add_hol hd _ (filtration_slots s w B hB) H hH, Matrix.trace_neg]

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
