import Papers.WP.Proof.AlgebraicGeometry.ActualBoundedFlatComplexBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveCechResidueExact
import Mathlib.Algebra.Homology.Embedding.Restriction

/-! Actual positive Čech exactness from a bounded integer-graded finite-projective model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] [IsLocalRing R]

private abbrev k (R : Type) [CommRing R] [IsLocalRing R] := IsLocalRing.ResidueField R

private abbrev residueComplexFunctor :
    CochainComplex (ModuleCat.{0} R) ℤ ⥤ CochainComplex (ModuleCat.{0} (k R)) ℤ :=
  (ModuleCat.extendScalars (IsLocalRing.residue R)).mapHomologicalComplex (ComplexShape.up ℤ)

private abbrev d (C : CochainComplex (ModuleCat.{0} R) ℤ) (n : ℤ) :=
  (C.d n (n + 1)).hom

omit [IsLocalRing R] in
private theorem exactAt_succ_iff (C : CochainComplex (ModuleCat.{0} R) ℤ) (n : ℤ) :
    C.ExactAt (n + 1) ↔ Function.Exact (d C n) (d C (n + 1)) := by
  rw [C.exactAt_iff' n (n + 1) (n + 1 + 1)
    (ComplexShape.prev_eq' _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl))
    (ComplexShape.next_eq' _ (show (ComplexShape.up ℤ).Rel (n + 1) (n + 1 + 1) from rfl))]
  exact ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (C.sc' n (n + 1) (n + 1 + 1))

/-- A single quasi-isomorphism from a bounded finite-projective model to the
original bounded flat complex transfers positive exactness from the original
closed residue field. The same map computes fibre cohomology by ordinary
scalar extension. -/
theorem actualFiniteProjectiveIntCechModel_positiveExact_of_residue
    {P C : CochainComplex (ModuleCat.{0} R) ℤ} (f : P ⟶ C) [QuasiIso f]
    (N : ℤ) (hPBound : ∀ n, N ≤ n → Subsingleton (P.X n))
    (hCBound : ∀ n, N ≤ n → Subsingleton (C.X n))
    (hPFinite : ∀ n, Module.Finite R (P.X n))
    (hPProjective : ∀ n, Module.Projective R (P.X n))
    (hCFlat : ∀ n, Module.Flat R (C.X n))
    (hFibre : ∀ (n : ℕ), Function.Exact ((d C n).lTensor (k R))
      ((d C ((n : ℤ) + 1)).lTensor (k R))) :
    ∀ (n : ℕ), Function.Exact (d C n) (d C ((n : ℤ) + 1)) := by
  let F := residueComplexFunctor (R := R)
  let : QuasiIso (F.map f) :=
    actualBoundedFlatComplex_baseChange_quasiIso (IsLocalRing.residue R) f N hPBound
      hCBound (fun n => letI := hPProjective n; Module.Flat.of_projective) hCFlat
  have hPFibre (n : ℕ) : Function.Exact ((d P n).lTensor (k R))
      ((d P ((n : ℤ) + 1)).lTensor (k R)) := by
    change Function.Exact (d (F.obj P) n) (d (F.obj P) ((n : ℤ) + 1))
    apply (exactAt_succ_iff (F.obj P) n).mp
    apply (exactAt_iff_of_quasiIsoAt (F.map f) ((n : ℤ) + 1)).mpr
    exact (exactAt_succ_iff (F.obj C) n).mpr (hFibre n)
  let PNat := P.restriction ComplexShape.embeddingUpNat
  have hP (n : ℕ) : Function.Exact (d P n) (d P ((n : ℤ) + 1)) := by
    have hPNat := actualBoundedFiniteProjectiveCech_positiveExact_of_residue PNat N.toNat
      (fun j hj => hPBound j (by omega)) (fun j => hPFinite j) (fun j => hPProjective j)
      (fun j => hPFibre j) n
    exact hPNat
  intro n
  apply (exactAt_succ_iff C n).mp
  exact (exactAt_iff_of_quasiIsoAt f ((n : ℤ) + 1)).mp ((exactAt_succ_iff P n).mpr (hP n))

end WP.AlgebraicGeometry
