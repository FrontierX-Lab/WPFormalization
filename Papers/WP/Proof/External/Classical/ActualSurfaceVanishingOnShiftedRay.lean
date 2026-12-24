import Papers.WP.Proof.External.Classical.ActualCutExactSequenceEuler

/-!
# Outer cohomology vanishes on a shifted ray if the determinant is positive

On the twists -(bm+1)X + amY the X-degree is negative. If ac > b², the
Y-degree grows without bound. Exact restriction propagates vanishing
from the ends of each row and column. This needs neither surface duality
nor any assumed bound on dimensions or on Euler characteristics.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.NefFoundations

variable {K : Type} [Field K] {T : Scheme.{0}} {p : T ⟶ Spec (CommRingCat.of K)}

theorem SurfaceCutExact.low {A B : SurfaceTerms K} {C : CurveTerms K}
    (h : SurfaceCutExact A B C) (hc : Subsingleton C.H₀) (ha : Subsingleton A.H₀) :
    Subsingleton B.H₀ := by
  obtain ⟨i, r, _, _, _, _, _, _, hr, _⟩ := h
  have hs : Function.Surjective i := fun v => (hr v).mp (Subsingleton.elim _ _)
  exact hs.subsingleton

theorem SurfaceCutExact.high {A B : SurfaceTerms K} {C : CurveTerms K}
    (h : SurfaceCutExact A B C) (hc : Subsingleton C.H₁) (hb : Subsingleton B.H₂) :
    Subsingleton A.H₂ := by
  obtain ⟨_, _, _, _, _, ε, k, _, _, _, _, _, _, hk, _⟩ := h
  have hi : Function.Injective k := by
    apply (injective_iff_map_eq_zero k).mpr
    intro v hv
    obtain ⟨w, rfl⟩ := (hk v).mp hv
    rw [show w = 0 from Subsingleton.elim _ _, map_zero]
  exact hi.subsingleton

private theorem descend_vanishing (P : ℕ → Prop) (n : ℕ)
    (step : ∀ i, n ≤ i → P (i + 1) → P i)
    (endpt : ∃ i, n ≤ i ∧ P i) : P n := by
  obtain ⟨i, hi, hP⟩ := endpt
  exact Nat.decreasingInduction (motive := fun j _ => n ≤ j → P j)
    (fun j _ ih hj => step j hj (ih (Nat.le_succ_of_le hj))) (fun _ => hP) hi le_rfl

/-- Data for a surface and two ample curves. The two effectiveness inputs
are the point cokernels of a nonzero map from the structure sheaf on X,
and a nonzero map into the canonical bundle on Y, respectively.
Only eventual vanishing separately for each row or column is required. -/
structure ExactSurfaceTwists (X Y Z : SurfacePointCut p) where
  S : ℕ → ℕ → SurfaceTerms K
  A : ℕ → ℕ → CurveTerms K
  B : ℕ → ℕ → CurveTerms K
  Ω : CurveTerms K
  restrictX : ∀ i j, SurfaceCutExact (S (i + 1) j) (S i j) (A i j)
  restrictY : ∀ i j, SurfaceCutExact (S i j) (S i (j + 1)) (B i j)
  cutXX : ∀ i j, CurveCutExact (A (i + 1) j) (A i j) X
  cutXY : ∀ i j, CurveCutExact (A i j) (A i (j + 1)) Y
  cutYY : ∀ j, CurveCutExact (B 0 j) (B 0 (j + 1)) Z
  effectiveX : ∀ i j, Nontrivial (A i j).H₀ →
    ∃ C : SurfacePointCut p, CurveCutExact (A 0 0) (A i j) C
  effectiveY : ∀ i j, Nontrivial (B i j).H₁ →
    ∃ C : SurfacePointCut p, CurveCutExact (B i j) Ω C
  vanishX : ∀ i j, ∃ k, i ≤ k ∧ Subsingleton (S k j).H₀
  vanishY : ∀ i j, ∃ k, j ≤ k ∧ Subsingleton (S i k).H₂

namespace ExactSurfaceTwists

variable {X Y Z : SurfacePointCut p} (E : ExactSurfaceTwists X Y Z)

theorem point_differences :
    SurfacePointDifferences (fun i j => (E.S i j).euler) X.rank Y.rank Z.rank :=
  ⟨fun i j => (E.A i j).euler, fun j => (E.B 0 j).euler,
    fun i j => (E.restrictX i j).euler, fun i j => (E.cutXX i j).euler,
    fun i j => (E.cutXY i j).euler, fun j => (E.restrictY 0 j).euler,
    fun j => (E.cutYY j).euler⟩

/-- One shift by -X makes every further X-restriction have negative degree. -/
theorem zero_low (ha : 0 < X.rank) (m : ℕ) :
    Subsingleton (E.S (Y.rank * m + 1) (X.rank * m)).H₀ := by
  obtain ⟨u, v, hX, _⟩ := E.point_differences.first_differences
  apply descend_vanishing (fun i => Subsingleton (E.S i (X.rank * m)).H₀)
    (Y.rank * m + 1) _ (E.vanishX _ _)
  intro i hi
  apply (E.restrictX i _).low
  by_contra! hn
  obtain ⟨C, hc⟩ := E.effectiveX i _ hn
  have hz := hX 0 0
  have he := hX i (X.rank * m)
  simp only [Nat.cast_zero, mul_zero, add_zero, sub_zero] at hz
  rw [Nat.cast_mul] at he
  have hlt := mul_lt_mul_of_pos_left
    (Nat.cast_lt.mpr (show Y.rank * m < i from hi) : ((Y.rank * m : ℕ) : ℝ) < i)
    (Nat.cast_pos.mpr ha)
  rw [Nat.cast_mul] at hlt
  linarith only [hc.euler, (E.restrictX 0 0).euler, (E.restrictX i (X.rank * m)).euler,
    hz, he, hlt, Nat.cast_nonneg (α := ℝ) C.rank]

/-- In the wrong determinant sign, high Y-restrictions cannot map to Ω.
Their H¹ vanishes, and exactness propagates H² vanishing back to the ray. -/
theorem zero_high_eventually (hp : (Y.rank : ℝ) ^ 2 < (X.rank : ℝ) * Z.rank) :
    ∃ n : ℕ, ∀ m, n ≤ m → Subsingleton (E.S (Y.rank * m + 1) (X.rank * m)).H₂ := by
  obtain ⟨u, v, _, hY⟩ := E.point_differences.first_differences
  obtain ⟨n, hn⟩ := exists_nat_gt ((E.Ω.euler - v + Y.rank) /
    ((X.rank : ℝ) * Z.rank - (Y.rank : ℝ) ^ 2))
  refine ⟨n, ?_⟩
  intro m hm
  have hb := (div_lt_iff₀ (sub_pos.mpr hp)).mp (hn.trans_le (Nat.cast_le.mpr hm))
  apply descend_vanishing (fun j => Subsingleton (E.S (Y.rank * m + 1) j).H₂)
    (X.rank * m) _ (E.vanishY _ _)
  intro j hj
  apply (E.restrictY _ j).high
  by_contra! hw
  obtain ⟨C, hc⟩ := E.effectiveY _ j hw
  have he := hY (Y.rank * m + 1) j
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul] at he
  have hle := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : ((X.rank * m : ℕ) : ℝ) ≤ j)
    (Nat.cast_nonneg (α := ℝ) Z.rank)
  rw [Nat.cast_mul] at hle
  linarith only [hc.euler, (E.restrictY (Y.rank * m + 1) j).euler,
    hb, he, hle, Nat.cast_nonneg (α := ℝ) C.rank]

end ExactSurfaceTwists

end WP.NefFoundations
