import Papers.WP.Proof.Topology.CompactRelativeDiskRadialNeighborhood
import Mathlib.Algebra.Exact.Sequence
import Mathlib.RingTheory.Finiteness.Finsupp

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.Topology
open WP.Topology.RationalMayerVietoris

namespace WP.Topology.RationalRelativeDisk

section Characteristic
variable {X : Type} [TopologicalSpace X] {B : Set X} (c : Attachment X B)
variable [T2Space X] (hB : IsCompact B)

abbrev totalHomology (n : ℕ) := RationalHomology.group X n
abbrev nearHomology (n : ℕ) := RationalHomology.group (neighborhood c) n
abbrev cellHomology (n : ℕ) := RationalHomology.group (openCell c) n
abbrev overlapHomology (n : ℕ) := RationalHomology.group ↥(neighborhood c ∩ openCell c) n
abbrev piecesHomology (n : ℕ) := nearHomology c n ⊞ cellHomology c n

def nearHomologyIso (n : ℕ) : nearHomology c n ≅ RationalHomology.group B n :=
  RationalHomology.homotopyEquivIso (neighborhoodHomotopyEquiv c hB) n

def cellHomologyIso (n : ℕ) : cellHomology c n ≅ RationalHomology.group Unit n :=
  RationalHomology.homotopyEquivIso (openCellHomotopyEquiv c) n

def overlapHomologyIso (n : ℕ) :
    overlapHomology c n ≅ RationalHomology.group RationalCircle.circle n :=
  RationalHomology.homotopyEquivIso (overlapHomotopyEquiv c) n ≪≫
    RationalHomology.homotopyEquivIso RationalCircle.circleBoundaryHomeomorph.symm.toHomotopyEquiv n

lemma cell_finite (n : ℕ) : Module.Finite ℚ (cellHomology c n) := by
  let := RationalHomology.finite_of_finite_totallyDisconnected Unit n
  exact (cellHomologyIso c n).symm.toLinearEquiv.finiteDimensional

lemma overlap_finite (n : ℕ) : Module.Finite ℚ (overlapHomology c n) := by
  let := RationalCircle.circle_finite n
  exact (overlapHomologyIso c n).symm.toLinearEquiv.finiteDimensional

lemma cell_positive_isZero (n : ℕ) (hn : n ≠ 0) : IsZero (cellHomology c n) :=
  (RationalHomology.isZero_positive_of_totallyDisconnected Unit n hn).of_iso (cellHomologyIso c n)

lemma overlap_higher_isZero (n : ℕ) : IsZero (overlapHomology c (n + 2)) :=
  (RationalCircle.circle_higher_isZero (n + 2) (by omega)).of_iso (overlapHomologyIso c (n + 2))

lemma cell_finrank (n : ℕ) : Module.finrank ℚ (cellHomology c n) = if n = 0 then 1 else 0 := by
  let := cell_finite c n
  rw [(cellHomologyIso c n).toLinearEquiv.finrank_eq]
  by_cases hn : n = 0
  · subst n
    simpa using RationalHomology.finrank_zero_finite Unit
  · let : Subsingleton (RationalHomology.group Unit n) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (RationalHomology.isZero_positive_of_totallyDisconnected Unit n hn)
    simpa only [ite_eq_right_iff.mpr (fun h => (hn h).elim)] using
      (Module.finrank_zero_of_subsingleton : Module.finrank ℚ (RationalHomology.group Unit n) = 0)

lemma overlap_finrank (n : ℕ) : Module.finrank ℚ (overlapHomology c n) =
    if n = 0 ∨ n = 1 then 1 else 0 := by
  let := overlap_finite c n
  rw [(overlapHomologyIso c n).toLinearEquiv.finrank_eq]
  exact RationalCircle.circle_finrank n

end Characteristic

section Relative
variable {X : Type} [TopologicalSpace X] {B : Set X} (c : Attachment X B)
variable [T2Space X] (hB : IsCompact B)
variable (hfinite : ∀ n, Module.Finite ℚ (RationalHomology.group B n))
variable (hzero : ∀ n, IsZero (RationalHomology.group B (n + 3)))

include hB hfinite in
lemma near_finite (n : ℕ) : Module.Finite ℚ (nearHomology c n) := by
  let := hfinite n
  exact (nearHomologyIso c hB n).symm.toLinearEquiv.finiteDimensional

include hB hfinite in
lemma pieces_finite (n : ℕ) : Module.Finite ℚ (piecesHomology c n) := by
  let := near_finite c hB hfinite n
  let := cell_finite c n
  exact (ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv.finiteDimensional

include hB hzero in
lemma near_higher_isZero (n : ℕ) : IsZero (nearHomology c (n + 3)) :=
  (hzero n).of_iso (nearHomologyIso c hB (n + 3))

include hB hzero in
lemma pieces_higher_isZero (n : ℕ) : IsZero (piecesHomology c (n + 3)) :=
  (biprod_isZero_iff _ _).mpr
    ⟨near_higher_isZero c hB hzero n, cell_positive_isZero c (n + 3) (by omega)⟩

include c hB hzero in
lemma total_higher_isZero (n : ℕ) : IsZero (totalHomology (X := X) (n + 3)) :=
  (exact_right (TopCat.of X) (neighborhood c) (openCell c)
    (cover c hB) (n + 2)).isZero_of_both_isZero
    (pieces_higher_isZero c hB hzero n) (overlap_higher_isZero c n)

/-- This is the real left end of the eight-object sequence: old H₂ need not vanish. -/
lemma second_pieces_mono :
    Mono (sumMap (TopCat.of X) (neighborhood c) (openCell c) (cover c hB) 2) :=
  (exact_middle (TopCat.of X) (neighborhood c) (openCell c) (cover c hB) 2).mono_g
    ((overlap_higher_isZero c 0).eq_of_src _ _)

include c hB hfinite in
lemma zero_finite : Module.Finite ℚ (totalHomology (X := X) 0) := by
  let := pieces_finite c hB hfinite 0
  have := sumMap_zero_epi (TopCat.of X) (neighborhood c) (openCell c) (cover c hB)
  exact Module.Finite.of_surjective
    (sumMap (TopCat.of X) (neighborhood c) (openCell c) (cover c hB) 0).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

include c hB hfinite in
lemma positive_finite (n : ℕ) : Module.Finite ℚ (totalHomology (X := X) (n + 1)) := by
  let := pieces_finite c hB hfinite (n + 1)
  let := overlap_finite c n
  let f := (sumMap (TopCat.of X) (neighborhood c) (openCell c) (cover c hB) (n + 1)).hom
  let g := (connecting (TopCat.of X) (neighborhood c) (openCell c) (cover c hB) n).hom
  have he : LinearMap.range f = LinearMap.ker g :=
    (exact_right (TopCat.of X) (neighborhood c) (openCell c) (cover c hB) n).moduleCat_range_eq_ker
  let : Module.Finite ℚ (LinearMap.ker g) := by
    rw [← he]
    exact Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  let : Module.Finite ℚ ((totalHomology (X := X) (n + 1)) ⧸ LinearMap.ker g) :=
    g.quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

include c hB hfinite in
theorem total_finite (n : ℕ) : Module.Finite ℚ (totalHomology (X := X) n) := by
  cases n with
  | zero => exact zero_finite c hB hfinite
  | succ n => exact positive_finite c hB hfinite n

/-- The existing singular Betti expression, not a definition by the cell counts. -/
def bettiEuler (T : Type) [TopologicalSpace T] : ℤ :=
  (Module.finrank ℚ (RationalHomology.group T 0) : ℤ) -
    Module.finrank ℚ (RationalHomology.group T 1) + Module.finrank ℚ (RationalHomology.group T 2)

include hB hfinite in
lemma pieces_finrank (n : ℕ) : Module.finrank ℚ (piecesHomology c n) =
    Module.finrank ℚ (RationalHomology.group B n) + if n = 0 then 1 else 0 := by
  let := near_finite c hB hfinite n
  let := cell_finite c n
  rw [(ModuleCat.biprodIsoProd _ _).toLinearEquiv.finrank_eq, Module.finrank_prod,
    (nearHomologyIso c hB n).toLinearEquiv.finrank_eq, cell_finrank]

include c hB hfinite in
theorem euler_step : bettiEuler X = bettiEuler B + 1 := by
  let Y : Fin 8 → ModuleCat ℚ := ![piecesHomology c 2, totalHomology (X := X) 2,
    overlapHomology c 1, piecesHomology c 1, totalHomology (X := X) 1,
    overlapHomology c 0, piecesHomology c 0, totalHomology (X := X) 0]
  let maps : (i : Fin 7) → Y i.castSucc ⟶ Y i.succ := fun
    | ⟨0, _⟩ => sumMap (TopCat.of X) (neighborhood c) (openCell c) (cover c hB) 2
    | ⟨1, _⟩ => connecting (TopCat.of X) (neighborhood c) (openCell c) (cover c hB) 1
    | ⟨2, _⟩ => leftMap (TopCat.of X) (neighborhood c) (openCell c) 1
    | ⟨3, _⟩ => sumMap (TopCat.of X) (neighborhood c) (openCell c) (cover c hB) 1
    | ⟨4, _⟩ => connecting (TopCat.of X) (neighborhood c) (openCell c) (cover c hB) 0
    | ⟨5, _⟩ => leftMap (TopCat.of X) (neighborhood c) (openCell c) 0
    | ⟨6, _⟩ => sumMap (TopCat.of X) (neighborhood c) (openCell c) (cover c hB) 0
    | ⟨n + 7, h⟩ => False.elim (by omega)
  let : ∀ i : Fin 8, Module.Finite ℚ (Y i) := fun i => by
    fin_cases i
    · exact pieces_finite c hB hfinite 2
    · exact positive_finite c hB hfinite 1
    · exact overlap_finite c 1
    · exact pieces_finite c hB hfinite 1
    · exact positive_finite c hB hfinite 0
    · exact overlap_finite c 0
    · exact pieces_finite c hB hfinite 0
    · exact zero_finite c hB hfinite
  have hi : Function.Injective (maps 0).hom :=
    (ModuleCat.mono_iff_injective _).mp (second_pieces_mono c hB)
  have hs : Function.Surjective (maps (Fin.last 6)).hom := by
    change Function.Surjective
      (sumMap (TopCat.of X) (neighborhood c) (openCell c) (cover c hB) 0).hom
    have := sumMap_zero_epi (TopCat.of X) (neighborhood c) (openCell c) (cover c hB)
    exact (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hex (i : Fin 6) : Function.Exact (maps i.castSucc).hom (maps i.succ).hom := by
    fin_cases i
    · exact LinearMap.exact_iff.mpr
        (exact_right (TopCat.of X) (neighborhood c) (openCell c)
          (cover c hB) 1).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_left (TopCat.of X) (neighborhood c) (openCell c)
          (cover c hB) 1).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_middle (TopCat.of X) (neighborhood c) (openCell c)
          (cover c hB) 1).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_right (TopCat.of X) (neighborhood c) (openCell c)
          (cover c hB) 0).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_left (TopCat.of X) (neighborhood c) (openCell c)
          (cover c hB) 0).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_middle (TopCat.of X) (neighborhood c) (openCell c)
          (cover c hB) 0).moduleCat_range_eq_ker.symm
  have he := Module.sum_neg_one_pow_finrank_eq_zero_of_exact (k := ℚ)
    (fun i : Fin 8 => (Y i : Type)) (fun i => (maps i).hom) hi hex hs
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ] at he
  norm_num only at he
  simp only [one_mul, neg_one_mul, add_zero] at he
  change (Module.finrank ℚ (piecesHomology c 2) : ℤ) +
    (-(Module.finrank ℚ (totalHomology (X := X) 2) : ℤ) +
      ((Module.finrank ℚ (overlapHomology c 1) : ℤ) +
        (-(Module.finrank ℚ (piecesHomology c 1) : ℤ) +
          ((Module.finrank ℚ (totalHomology (X := X) 1) : ℤ) +
            (-(Module.finrank ℚ (overlapHomology c 0) : ℤ) +
              ((Module.finrank ℚ (piecesHomology c 0) : ℤ) +
                -(Module.finrank ℚ (totalHomology (X := X) 0) : ℤ))))))) = 0 at he
  rw [overlap_finrank, overlap_finrank, pieces_finrank c hB hfinite,
    pieces_finrank c hB hfinite, pieces_finrank c hB hfinite] at he
  norm_num at he
  dsimp only [bettiEuler]
  simp only [totalHomology] at he
  omega

end Relative
end WP.Topology.RationalRelativeDisk
