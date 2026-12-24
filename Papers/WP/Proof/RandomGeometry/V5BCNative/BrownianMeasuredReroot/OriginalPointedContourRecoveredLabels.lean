import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointPairing
import Mathlib.Data.Int.ConditionallyCompleteOrder

/-! The recovered diagonal edges have the actual re-pointed distance
labels, and their minimum follows from an actual incident dart at the
new distinguished vertex. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)

local notation "D" => Dart n
local notation "F" => c.facePermutation p
local notation "G" => c.contour.successorGraph

private def faceAt (d : D) (i : Fin 4) : D := ((F : D → D)^[i.val]) d

private theorem exists_faceAt (d e : D) (h : (⟦e⟧ : RepointedFace c p) = ⟦d⟧) :
    ∃ i : Fin 4, faceAt c p d i = e := by
  have hCycle : (F : Equiv.Perm D).SameCycle d e := Quotient.exact h.symm
  have hPow : (F : Equiv.Perm D) ^ 4 = 1 := by
    apply Equiv.ext
    intro x
    simpa only [Equiv.Perm.coe_pow,Equiv.Perm.one_apply] using
      (c.facePermutation_exact_four p x).1
  have hOrder : orderOf (F : Equiv.Perm D) ≤ 4 :=
    Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hPow)
  obtain ⟨k,hk,hr⟩ := hCycle.exists_pow_eq'
  exact ⟨⟨k,hk.trans_le hOrder⟩,by simpa only [faceAt,Equiv.Perm.coe_pow] using hr⟩

private theorem dartVertex_surjective : Function.Surjective c.dartVertex := by
  rintro (_ | v)
  · obtain ⟨v,hv⟩ := c.contour.minimum_attained
    obtain ⟨i,rfl⟩ := c.visits v
    have hi := (c.target_eq_none_iff i).mpr hv
    exact ⟨(i,true),by simp [FiniteLabelledContour.dartVertex,edgeTarget,hi]⟩
  · obtain ⟨i,rfl⟩ := c.visits v
    exact ⟨(i,false),rfl⟩

/-- The new distance labels differ by at most one across a recovered
diagonal. Opposite descending corners have equal labels. -/
theorem repointedDiagonalFlip_distance_step (r : Option V)
    (d : RepointedDescendingDart c r) :
    let e := c.repointedDiagonalFlip p r d
    (G).dist (c.dartVertex d.val) r ≤ (G).dist (c.dartVertex e.val) r + 1 ∧
      (G).dist (c.dartVertex e.val) r ≤ (G).dist (c.dartVertex d.val) r + 1 := by
  intro e
  let dist (k : D) := (G).dist (c.dartVertex k) r
  have hNext (k : D) : c.dartVertex (F k) = c.dartVertex (dartFlip k) :=
    c.facePermutation_moves_to_endpoint p k
  have hStep (k : D) : dist (F k) + 1 = dist k ∨ dist k + 1 = dist (F k) :=
    c.repointed_distance_step r _ _
      ((c.adjacent_iff_exists_dart _ _).mpr ⟨k,rfl,(hNext k).symm⟩)
  have hDesc (k : RepointedDescendingDart c r) :
      dist (F k.val) + 1 = dist k.val := by
    change (G).dist (c.dartVertex (F k.val)) r + 1 = (G).dist (c.dartVertex k.val) r
    rw [hNext]
    exact k.property
  have hCycle : F (F (F (F d.val))) = d.val := by
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using
      (c.facePermutation_exact_four p d.val).1
  obtain ⟨j,hj⟩ := exists_faceAt c p d.val e.val
    (c.repointedDiagonalFlip_spec p r d).2
  change dist d.val ≤ dist e.val + 1 ∧ dist e.val ≤ dist d.val + 1
  rw [←hj]
  have hDescD := hDesc d
  have hDescE := hDesc e
  rw [←hj] at hDescE
  fin_cases j
  · simp [faceAt]
  · simp only [faceAt,Function.iterate_succ_apply',Function.iterate_zero_apply]
    omega
  · have hStep₁ := hStep (F d.val)
    have hStep₃ := hStep (F (F (F d.val)))
    rw [hCycle] at hStep₃
    simp only [faceAt,Function.iterate_succ_apply',Function.iterate_zero_apply] at hDescE ⊢
    omega
  · simp only [faceAt,Function.iterate_succ_apply',Function.iterate_zero_apply] at hDescE ⊢
    rw [hCycle] at hDescE
    omega

/-- The actual re-pointed distance labels, shifted to be zero at the
chosen old root, reach their least value at a neighbor of the new point. -/
theorem repointed_minimum_label (r o : Option V) :
    (⨅ d : RepointedDescendingDart c r,
      ((G).dist (c.dartVertex d.val) r : ℤ) - (G).dist o r) = 1 - ((G).dist o r : ℤ) := by
  obtain ⟨u,hs⟩ := dartVertex_surjective c r
  have hAdj := (c.adjacent_iff_exists_dart _ _).mpr ⟨u,rfl,rfl⟩
  have hOne : (G).dist (c.dartVertex (dartFlip u)) r = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (hs ▸ hAdj.symm)
  have hFlip : dartFlip (dartFlip u) = u := (dartFlip : Equiv.Perm D).left_inv u
  let v : RepointedDescendingDart c r := ⟨dartFlip u, by
    unfold repointedDescends
    rw [hFlip,hs,SimpleGraph.dist_self,hOne]⟩
  letI : Nonempty (RepointedDescendingDart c r) := ⟨v⟩
  let f (d : RepointedDescendingDart c r) :=
    ((G).dist (c.dartVertex d.val) r : ℤ) - (G).dist o r
  have hLower (d : RepointedDescendingDart c r) : 1 - ((G).dist o r : ℤ) ≤ f d := by
    have hd := d.property
    unfold repointedDescends at hd
    dsimp only [f]
    omega
  have hBdd : BddBelow (Set.range f) := ⟨_, by rintro _ ⟨d,rfl⟩; exact hLower d⟩
  have hEval : f v = 1 - ((G).dist o r : ℤ) := by simp only [f,v,hOne,Nat.cast_one]
  exact le_antisymm ((ciInf_le hBdd v).trans_eq hEval) (le_ciInf hLower)

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
