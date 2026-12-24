import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopeRay

/-! Realizing signed degree lists as multiplicity vectors. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope

open Universal

variable {m : ℕ}

def degrees (l : Fin m → ℕ) := (backgroundDegrees l).map Int.ofNat

theorem degrees_bound (l : Fin m → ℕ) : ∀ i ∈ degrees l, 2 ≤ i := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨j,_,rfl⟩ := (mem_backgroundDegrees l a).mp ha
  simp only [Int.ofNat_eq_natCast]
  omega

theorem degrees_sum (l : Fin m → ℕ) (hl : l ∈ backgrounds m) :
    (degrees l).sum = (m : ℤ) + (degrees l).length := by
  have h := background_dimension l hl
  simp only [degrees,List.length_map]
  have ht : ((backgroundDegrees l).map Int.ofNat).sum = ((backgroundDegrees l).sum : ℤ) := by
    simp
    rfl
  rw [ht,h,Nat.cast_add]

theorem degrees_inj (l v : Fin m → ℕ) (h : (degrees l).Perm (degrees v)) : l = v := by
  have he : (backgroundDegrees l).Perm (backgroundDegrees v) := by
    simpa [degrees,List.map_map,Function.comp_def] using h.map Int.toNat
  funext j
  rw [← background_count_at l j,← background_count_at v j]
  exact he.count_eq _

private theorem realize (m : ℕ) (d : List ℤ) (hd : ∀ i ∈ d, 2 ≤ i)
    (hb : d.sum ≤ (m : ℤ) + d.length) :
    ∃ l : Fin m → ℕ, d.Perm (degrees l) ∧
      ((∑ i, (i.val+1) * l i : ℕ) : ℤ) + d.length = d.sum := by
  induction d with
  | nil =>
    refine ⟨fun _ => 0,?_,by simp⟩
    have hnil (L : List (Fin m)) : L.flatMap (fun _ => ([] : List ℕ)) = [] := by
      induction L <;> simp_all
    simp [degrees,backgroundDegrees,hnil]
  | cons x d ih =>
    have hx := hd x List.mem_cons_self
    have ht := fun i hi => hd i (List.mem_cons_of_mem x hi)
    rw [List.sum_cons,List.length_cons] at hb
    obtain ⟨l,hp,hs⟩ := ih ht (by omega)
    have hu := Descendant.twice d ht
    let i : Fin m := ⟨x.toNat-2,by omega⟩
    let v := Function.update l i (l i+1)
    have hv : 0 < v i := by simp [v]
    have he := background_cons_update_perm v i hv
    unfold v at he
    rw [update_raise_lower] at he
    refine ⟨v,?_,?_⟩
    · have hf := he.map Int.ofNat
      rw [List.map_cons,show Int.ofNat (i.val + 2) = x by simp [i]; omega] at hf
      exact (hp.cons x).trans hf
    unfold v
    rw [background_degree_update,List.length_cons,List.sum_cons]
    simp only [i,mul_one,Nat.cast_add,Nat.cast_one]
    omega

theorem represented (m : ℕ) (d : List ℤ) (hd : ∀ i ∈ d, 2 ≤ i)
    (hs : d.sum = (m : ℤ) + d.length) :
    ∃ l ∈ backgrounds m, d.Perm (degrees l) := by
  obtain ⟨l,hp,hl⟩ := realize m d hd hs.le
  exact ⟨l,(mem_backgrounds_iff _ _).mpr (by omega),hp⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope
