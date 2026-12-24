import Papers.WP.Proof.External.Classical.ActualSurfaceVanishingOnShiftedRay

/-!
# One-curve rank bounds

At a point cut the map on first cohomology is surjective. At a surface
cut the lost second cohomology has rank at most that of first cohomology
on the curve. These bounds require neither duality nor a vanishing theorem.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.NefFoundations

variable {K : Type} [Field K] {T : Scheme.{0}} {p : T ⟶ Spec (CommRingCat.of K)}

/-- The two terminal ranks of a surface restriction. -/
theorem SurfaceCutExact.second_bounds {A B : SurfaceTerms K} {C : CurveTerms K}
    (h : SurfaceCutExact A B C) :
    Module.finrank K B.H₂ ≤ Module.finrank K A.H₂ ∧
      Module.finrank K A.H₂ ≤ Module.finrank K B.H₂ + Module.finrank K C.H₁ := by
  obtain ⟨_, _, _, _, _, d, k, _, _, _, _, _, _, hk, hs⟩ := h
  let _ := A.finite₂
  let _ := C.finite₁
  refine ⟨LinearMap.finrank_le_finrank_of_surjective hs, ?_⟩
  have e := k.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, hk.linearMap_ker_eq] at e
  exact e.symm.le.trans (Nat.add_le_add_left d.finrank_range_le _)

/-- Cutting a curve by points increases H¹ when passing to the kernel. -/
theorem CurveCutExact.first_bound {A B : CurveTerms K} {C : SurfacePointCut p}
    (h : CurveCutExact A B C) : Module.finrank K B.H₁ ≤ Module.finrank K A.H₁ := by
  obtain ⟨_, _, _, _, _, _, _, _, hs⟩ := h
  let _ := A.finite₁
  exact LinearMap.finrank_le_finrank_of_surjective hs

/-- Zero sections propagate in the negative direction. -/
theorem CurveCutExact.zero_left {A B : CurveTerms K} {C : SurfacePointCut p}
    (h : CurveCutExact A B C) (hz : Subsingleton B.H₀) : Subsingleton A.H₀ := by
  obtain ⟨_, _, _, _, hi, _⟩ := h
  exact hi.subsingleton

/-- Only the first curve enters the interior of the grid. The second
curve is needed on the i=0 axis. -/
structure OneCurveTwists (X Y Z : SurfacePointCut p) where
  S : ℕ → ℕ → SurfaceTerms K
  A : ℕ → ℕ → CurveTerms K
  B : ℕ → CurveTerms K
  restrictX : ∀ i j, SurfaceCutExact (S (i + 1) j) (S i j) (A i j)
  restrictY : ∀ j, SurfaceCutExact (S 0 j) (S 0 (j + 1)) (B j)
  cutXX : ∀ i j, CurveCutExact (A (i + 1) j) (A i j) X
  cutXY : ∀ i j, CurveCutExact (A i j) (A i (j + 1)) Y
  cutYY : ∀ j, CurveCutExact (B j) (B (j + 1)) Z
  effective : ∀ m, Nontrivial (A (Y.rank * m + 1) (X.rank * m)).H₀ →
    ∃ C : SurfacePointCut p, CurveCutExact (A 0 0) (A (Y.rank * m + 1) (X.rank * m)) C
  vanish : ∀ m, ∃ k, Y.rank * m + 1 ≤ k ∧ Subsingleton (S k (X.rank * m)).H₀

namespace OneCurveTwists

variable {X Y Z : SurfacePointCut p} (E : OneCurveTwists X Y Z)

theorem point_differences :
    SurfacePointDifferences (fun i j => (E.S i j).euler) X.rank Y.rank Z.rank :=
  ⟨fun i j => (E.A i j).euler, fun j => (E.B j).euler,
    fun i j => (E.restrictX i j).euler, fun i j => (E.cutXX i j).euler,
    fun i j => (E.cutXY i j).euler, fun j => (E.restrictY j).euler,
    fun j => (E.cutYY j).euler⟩

/-- The second cohomology is nonincreasing along the positive axis. -/
theorem second_axis (j : ℕ) :
    Module.finrank K (E.S 0 j).H₂ ≤ Module.finrank K (E.S 0 0).H₂ := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (E.restrictY j).second_bounds.1.trans ih

/-- A bound at the last step controls every preceding H¹ contribution. -/
theorem second_grid (i j : ℕ) :
    Module.finrank K (E.S i j).H₂ ≤
      Module.finrank K (E.S 0 0).H₂ + i * Module.finrank K (E.A i j).H₁ := by
  induction i with
  | zero => simpa using E.second_axis j
  | succ i ih =>
    apply (E.restrictX i j).second_bounds.2.trans
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have h := (E.cutXX i j).first_bound
    exact Nat.add_le_add (ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)) h

end OneCurveTwists

end WP.NefFoundations
