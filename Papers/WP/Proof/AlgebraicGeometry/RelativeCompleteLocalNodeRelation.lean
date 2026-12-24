import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicLimit
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodalRelationCorrection

/-! The exact node equation in the complete local algebra, with its original closed-fibre coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing

namespace WP.AlgebraicGeometry

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Changing the coordinate lifts modulo the base ideal preserves the generated relative ideal. -/
theorem relativeNodalCoordinateIdeal_eq_of_congruent (J : Ideal B) {u v u' v' : B}
    (hu : u' - u ∈ J) (hv : v' - v ∈ J) :
    J ⊔ Ideal.span {u', v'} = J ⊔ Ideal.span {u, v} := by
  have hinclude {a b a' b' : B} (ha : a' - a ∈ J) (hb : b' - b ∈ J) :
      J ⊔ Ideal.span {a', b'} ≤ J ⊔ Ideal.span {a, b} := by
    refine sup_le le_sup_left (Ideal.span_le.mpr ?_)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · have h := (J ⊔ Ideal.span {a, b}).add_mem (Ideal.mem_sup_left ha)
        (Ideal.mem_sup_right (Ideal.subset_span (by simp) : a ∈ Ideal.span {a, b}))
      simpa using h
    · have h := (J ⊔ Ideal.span {a, b}).add_mem (Ideal.mem_sup_left hb)
        (Ideal.mem_sup_right (Ideal.subset_span (by simp) : b ∈ Ideal.span {a, b}))
      simpa using h
  exact le_antisymm (hinclude hu hv) (hinclude (sub_mem_comm_iff.mp hu) (sub_mem_comm_iff.mp hv))

private structure NodalApproximation (f : A →+* B) (I : Ideal A) (u₀ v₀ : B) (n : ℕ) where
  u : B
  v : B
  h : A
  u_close : u - u₀ ∈ I.map f
  v_close : v - v₀ ∈ I.map f
  h_mem : h ∈ I
  error_mem : u * v - f h ∈ (I.map f) ^ (n + 1)

/-- Lifts of the two closed-fibre generators with zero product can be corrected without changing the closed-fibre coordinates, so the product is the image of an actual base parameter. -/
theorem completeLocalNodalRelation [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal A) A] [IsAdicComplete (maximalIdeal B) B]
    (f : A →+* B) [IsLocalHom f] (u₀ v₀ : B)
    (hres : Function.Surjective ((residue B).comp f))
    (hmax : maximalIdeal B ≤ (maximalIdeal A).map f ⊔ Ideal.span {u₀, v₀})
    (hproduct : u₀ * v₀ ∈ (maximalIdeal A).map f) :
    ∃ u v : B, ∃ h ∈ maximalIdeal A,
      u - u₀ ∈ (maximalIdeal A).map f ∧ v - v₀ ∈ (maximalIdeal A).map f ∧ u * v = f h := by
  let I := maximalIdeal A
  let J := I.map f
  let State (n : ℕ) := NodalApproximation f I u₀ v₀ n
  have hnext (n : ℕ) (s : State n) : ∃ t : State (n + 1),
      t.u - s.u ∈ J ^ (n + 1) ∧ t.v - s.v ∈ J ^ (n + 1) ∧ t.h - s.h ∈ I ^ (n + 1) := by
    have hmax' : maximalIdeal B ≤ J ⊔ Ideal.span {s.u, s.v} := by
      rw [relativeNodalCoordinateIdeal_eq_of_congruent J s.u_close s.v_close]
      exact hmax
    obtain ⟨u, v, h, hu, hv, hh, herr⟩ := relativeNodalRelation_correct f I s.u s.v s.h (n + 1)
      (Nat.succ_pos n) s.error_mem (relativeNodalCoordinateDecomposition f s.u s.v hres hmax')
    have hpower : J ^ (n + 1) ≤ J := Ideal.pow_le_self (Nat.succ_ne_zero n)
    have hu₀ : u - u₀ ∈ J := by
      rw [← sub_add_sub_cancel u s.u u₀]
      exact J.add_mem (hpower hu) s.u_close
    have hv₀ : v - v₀ ∈ J := by
      rw [← sub_add_sub_cancel v s.v v₀]
      exact J.add_mem (hpower hv) s.v_close
    have hh₀ : h ∈ I := by
      simpa using I.add_mem (Ideal.pow_le_self (Nat.succ_ne_zero n) hh) s.h_mem
    exact ⟨⟨u, v, h, hu₀, hv₀, hh₀, herr⟩, hu, hv, hh⟩
  let next (n : ℕ) (s : State n) : State (n + 1) := Classical.choose (hnext n s)
  let initial : State 0 := ⟨u₀, v₀, 0, by simp, by simp, I.zero_mem, by simpa [I] using hproduct⟩
  let seq : (n : ℕ) → State n := fun n => Nat.rec initial next n
  have hstep (n : ℕ) : (seq (n + 1)).u - (seq n).u ∈ J ^ (n + 1) ∧
      (seq (n + 1)).v - (seq n).v ∈ J ^ (n + 1) ∧ (seq (n + 1)).h - (seq n).h ∈ I ^ (n + 1) :=
    Classical.choose_spec (hnext n (seq n))
  let : IsAdicComplete J B := adicComplete_of_le_localMaximalIdeal J (map_maximalIdeal_le f)
  obtain ⟨u, hu⟩ := adicLimit_of_successive_sub_mem J (fun n => (seq n).u)
    (fun n => Ideal.pow_le_pow_right n.le_succ (hstep n).1)
  obtain ⟨v, hv⟩ := adicLimit_of_successive_sub_mem J (fun n => (seq n).v)
    (fun n => Ideal.pow_le_pow_right n.le_succ (hstep n).2.1)
  obtain ⟨h, hh⟩ := adicLimit_of_successive_sub_mem I (fun n => (seq n).h)
    (fun n => Ideal.pow_le_pow_right n.le_succ (hstep n).2.2)
  refine ⟨u, v, h, ?_, ?_, ?_, ?_⟩
  · have hsum := I.add_mem (show h - (seq 1).h ∈ I by simpa only [pow_one] using hh 1) (seq 1).h_mem
    rw [sub_add_cancel] at hsum
    exact hsum
  · rw [← sub_add_sub_cancel u (seq 1).u u₀]
    exact J.add_mem (by simpa using hu 1) (seq 1).u_close
  · rw [← sub_add_sub_cancel v (seq 1).v v₀]
    exact J.add_mem (by simpa using hv 1) (seq 1).v_close
  · apply sub_eq_zero.mp
    apply IsHausdorff.haus (inferInstance : IsHausdorff J B)
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hmul : u * v - (seq n).u * (seq n).v ∈ J ^ n := by
      rw [show u * v - (seq n).u * (seq n).v =
        (u - (seq n).u) * v + (seq n).u * (v - (seq n).v) by ring]
      exact (J ^ n).add_mem (Ideal.mul_mem_right v (J ^ n) (hu n)) ((J ^ n).mul_mem_left _ (hv n))
    have hbase : f h - f (seq n).h ∈ J ^ n := by
      rw [← map_sub, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem f (hh n)
    have herror : (seq n).u * (seq n).v - f (seq n).h ∈ J ^ n :=
      Ideal.pow_le_pow_right n.le_succ (seq n).error_mem
    rw [show u * v - f h = (u * v - (seq n).u * (seq n).v) +
      ((seq n).u * (seq n).v - f (seq n).h) - (f h - f (seq n).h) by ring]
    exact (J ^ n).sub_mem ((J ^ n).add_mem hmul herror) hbase

end WP.AlgebraicGeometry
