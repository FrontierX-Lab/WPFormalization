import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionIrreducible
import Papers.WP.Proof.AlgebraicGeometry.ActualBridgeGenusFromRetainedBranches

/-! All original markings may be forgotten on irreducible curves of genus at least two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private def singleComponent (X : Scheme.{0}) [IrreducibleSpace X] :
    Fin (0 + 1) ≃ IrreducibleComponent X where
  toFun _ := ⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _⟩
  invFun _ := 0
  left_inv j := (Fin.eq_zero j).symm
  right_inv Z := by
    apply Subtype.ext
    obtain ⟨Z, hZ⟩ := Z
    change Z ∈ irreducibleComponents X at hZ
    rw [irreducibleComponents_eq_singleton] at hZ
    exact (Set.mem_singleton_iff.mp hZ).symm

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsNoetherian X] [IsReduced X] [IrreducibleSpace X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)

include hNodal hDim

theorem finite_irreducible_unmarked
    (s : Fin 0 → (Spec (CommRingCat.of K) ⟶ X))
    (hg : 2 ≤ Module.finrank K (nativeStructureCohomology q 1)) :
    Finite (MarkedFamilyIso q q s s) := by
  let e := singleComponent X
  apply finite_actualNumericallyStableNodalMarkedAutomorphisms q e s (fun i => Fin.elim0 i)
    hNodal hDim
  intro j
  have ht := actualUnmarkedNormalizedBranchTotal q e s hNodal hDim
  have h := actualNodalConductor_nativeGenusFormula q e hNodal hDim
  have one (f : Fin (0 + 1) → ℕ) : (∑ l, f l) = f j :=
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun l _ hn =>
      (hn ((Fin.eq_zero l).trans (Fin.eq_zero j).symm)).elim
  rw [one] at ht h
  change 2 < 2 * Module.finrank K
    (nativeStructureCohomology (actualNormalizedComponentGround q e j) 1) +
      Nat.card (originalNormalizedSpecialPoints q e s j)
  omega

omit hNodal hDim in
theorem forget_all_stable {S : Scheme.{0}} {g n : ℕ} (p : S ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S g n) (hg : 2 ≤ g) (hF : ActualMarkedIrreducibleFibres F)
    (i : Fin 0 ↪ Fin n) :
    HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i F) := by
  intro L _ _ y
  let A := actualPrestableSelectedMarks i F
  let _ : CharZero L := actualPointedPrestableGeometricFibre_charZero y (p ≫ Spec.algebraMap ℚ ℂ)
  let _ : IsReduced (pullback A.projection y) := actualPointedPrestableGeometricFibre_isReduced A y
  let _ : IsNoetherian (pullback A.projection y) :=
    actualPointedPrestableGeometricFibre_isNoetherian A y
  let _ : IrreducibleSpace ↥(pullback A.projection y) := hF L y
  let T := A.geometricFibres L y
  let _ : IsProper (pullback.snd A.projection y) := T.proper
  exact finite_irreducible_unmarked (pullback.snd A.projection y) T.nodal T.dimension.le
    (fibreMarks A y) (hg.trans_eq T.genus.symm)

end WP.AlgebraicGeometry.MarkedCurves
