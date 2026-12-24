import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! Weighted DVV on the original geometric pairing for the uniform degree lists. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open WP.Analysis.DifferentialPolynomials

private theorem low_prefix {d : List ℤ} (hd : ∀ i ∈ d, i = 2)
    {k : ℤ} (hk : k ≤ 4) : Narrow (k :: d) := by
  rw [List.eq_replicate_of_mem hd]
  exact narrow_twos _ _ (.inl hk)

theorem dvv_twos (g pivot : ℕ) (d : List ℤ) (hp : pivot ≤ 3)
    (hd : ∀ i ∈ d, i = 2) (hc : 2 ≤ complexity g (d.length + 1)) :
    weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d := by
  let P := topologicalPsiTheory
  have hw (j : ℕ) (e : List ℤ) (he : Narrow e) :
      weighted geometricPsi j e = weighted P.psi j e :=
    congrArg (doubleWeight e * ·) (narrow_agree P _ _ he)
  have h₀ : ∀ i ∈ d, 0 ≤ i := by intro i hi; rw [hd i hi]; decide
  rw [hw _ _ (low_prefix hd (by omega)), P.dvv _ _ _ h₀ hc, dvvRHS, dvvRHS]
  have hs (I : Finset ℕ) : ∀ i ∈ selected d I, i = 2 := by
    intro i hi
    exact hd i ((selected_partition_perm d I).mem_iff.mp (List.mem_append_left _ hi))
  have hf (j : ℕ) (hj : j ∈ Finset.range d.length) :
      Narrow (((pivot : ℤ)+d[j]!-1) :: d.eraseIdx j) := by
    apply low_prefix (fun i hi => hd i (List.mem_of_mem_eraseIdx hi))
    have hl := Finset.mem_range.mp hj
    rw [getElem!_pos d j hl,hd _ (List.getElem_mem _)]
    omega
  have hu (u : ℕ) (h : u ∈ Finset.range (pivot-1)) :
      Narrow ((u : ℤ) :: ((pivot : ℤ)-2-u) :: d) := by
    have := Finset.mem_range.mp h
    rcases (show u = 0 ∨ (pivot : ℤ)-2-u = 0 by omega) with h|h
    · rw [h,Nat.cast_zero]
      exact (low_prefix hd (k := (pivot : ℤ)-2-0) (by omega)).zeros 1
    rw [h]
    exact ((low_prefix hd (k := (u : ℤ)) (by omega)).zeros 1).perm (List.Perm.swap _ _ _)
  have hw₁ := fun j hj => hw g _ (hf j hj)
  have hw₂ := fun u hu' => hw (g-1) _ (hu u hu')
  simp +contextual only [hw₁,hw₂]
  congr 2
  refine Finset.sum_congr rfl fun u hu' => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun I _ => ?_
  have := Finset.mem_range.mp hu'
  rw [hw j _ (low_prefix (hs I) (by omega)),hw _ _ (low_prefix (hs _) (by omega))]

theorem dvv_two_single (g : ℕ) (x : ℤ) (hx : 0 ≤ x) (hc : 2 ≤ complexity g 2) :
    weighted geometricPsi g [2,x] = dvvRHS geometricPsi g 2 [x] := by
  let P := topologicalPsiTheory
  have hw (j : ℕ) (e : List ℤ) (he : Narrow e) :
      weighted geometricPsi j e = weighted P.psi j e :=
    congrArg (doubleWeight e * ·) (narrow_agree P _ _ he)
  have h : Narrow [x] := narrow_twos x 0 (.inr (by decide))
  have h₂ : Narrow [2,x] :=
    (narrow_twos x 1 (.inr (by decide))).perm (List.Perm.swap _ _ [])
  have he := P.dvv g 2 [x] (by simpa) hc
  rw [hw _ _ h₂,show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,he,dvvRHS,dvvRHS]
  have hw' (j : ℕ) (I : Finset ℕ) := hw j (0 :: selected [x] I) ((h.select I).zeros 1)
  simp only [List.length_singleton,show 2 - 1 = (1 : ℕ) by decide,Finset.sum_range_one,
    List.getElem!_cons_zero,List.eraseIdx_cons_zero,Nat.cast_ofNat,Nat.cast_zero,
    sub_self,hw']
  rw [hw g [2 + x - 1] (narrow_twos _ 0 (.inr (by decide))),hw (g-1) [0,0,x] (h.zeros 2)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal
