import Papers.WP.Proof.Topology.SingleDiskRadialNeighborhood
import Mathlib.Algebra.Exact.Sequence
import Mathlib.RingTheory.Finiteness.Finsupp

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open WP.Topology.RationalMayerVietoris

namespace WP.Topology.RationalSingleDisk

section Characteristic
variable {X : Type} [TopologicalSpace X] {B : Set X} (c : Attachment X B) [T2Space X]

abbrev totalHomology (n : ℕ) := RationalHomology.group X n
abbrev nearHomology (n : ℕ) := RationalHomology.group (neighborhood c) n
abbrev cellHomology (n : ℕ) := RationalHomology.group (openCell c) n
abbrev overlapHomology (n : ℕ) := RationalHomology.group ↥(neighborhood c ∩ openCell c) n
abbrev piecesHomology (n : ℕ) := nearHomology c n ⊞ cellHomology c n

def nearHomologyIso (n : ℕ) : nearHomology c n ≅ RationalHomology.group B n :=
  RationalHomology.homotopyEquivIso (neighborhoodHomotopyEquiv c) n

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

section Graph
variable {X V J : Type} [TopologicalSpace X] (d : RationalNativeGraph.Data X V J)
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace J] [DiscreteTopology J]
variable [Finite V] [Finite J] [T2Space X] (c : Attachment X d.carrier)
include d c

lemma near_finite (n : ℕ) : Module.Finite ℚ (nearHomology c n) := by
  let := RationalNativeGraph.finite d n
  exact (nearHomologyIso c n).symm.toLinearEquiv.finiteDimensional

lemma pieces_finite (n : ℕ) : Module.Finite ℚ (piecesHomology c n) := by
  let := near_finite d c n
  let := cell_finite c n
  exact (ModuleCat.biprodIsoProd _ _).symm.toLinearEquiv.finiteDimensional

lemma near_higher_isZero (n : ℕ) : IsZero (nearHomology c (n + 2)) :=
  (RationalNativeGraph.higher_isZero d n).of_iso (nearHomologyIso c (n + 2))

lemma pieces_higher_isZero (n : ℕ) : IsZero (piecesHomology c (n + 2)) :=
  (biprod_isZero_iff _ _).mpr
    ⟨near_higher_isZero d c n, cell_positive_isZero c (n + 2) (by omega)⟩

lemma total_higher_isZero (n : ℕ) : IsZero (totalHomology (X := X) (n + 3)) :=
  (exact_right (TopCat.of X) (neighborhood c) (openCell c) (cover c) (n + 2)).isZero_of_both_isZero
    (pieces_higher_isZero d c (n + 1)) (overlap_higher_isZero c n)

lemma second_mono : Mono (connecting (TopCat.of X) (neighborhood c) (openCell c) (cover c) 1) :=
  (exact_right (TopCat.of X) (neighborhood c) (openCell c) (cover c) 1).mono_g
    ((pieces_higher_isZero d c 0).eq_of_src _ _)

lemma second_finite : Module.Finite ℚ (totalHomology (X := X) 2) := by
  let := overlap_finite c 1
  exact Module.Finite.of_injective
    (connecting (TopCat.of X) (neighborhood c) (openCell c) (cover c) 1).hom
    ((ModuleCat.mono_iff_injective _).mp (second_mono d c))

lemma zero_finite : Module.Finite ℚ (totalHomology (X := X) 0) := by
  let := pieces_finite d c 0
  have := sumMap_zero_epi (TopCat.of X) (neighborhood c) (openCell c) (cover c)
  exact Module.Finite.of_surjective
    (sumMap (TopCat.of X) (neighborhood c) (openCell c) (cover c) 0).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

lemma first_finite : Module.Finite ℚ (totalHomology (X := X) 1) := by
  let := pieces_finite d c 1
  let := overlap_finite c 0
  let f := (sumMap (TopCat.of X) (neighborhood c) (openCell c) (cover c) 1).hom
  let g := (connecting (TopCat.of X) (neighborhood c) (openCell c) (cover c) 0).hom
  have he : LinearMap.range f = LinearMap.ker g :=
    (exact_right (TopCat.of X) (neighborhood c) (openCell c) (cover c) 0).moduleCat_range_eq_ker
  let : Module.Finite ℚ (LinearMap.ker g) := by
    rw [← he]
    exact Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  let : Module.Finite ℚ ((totalHomology (X := X) 1) ⧸ LinearMap.ker g) :=
    g.quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

theorem total_finite (n : ℕ) : Module.Finite ℚ (totalHomology (X := X) n) := by
  rcases n with _ | _ | _ | n
  · exact zero_finite d c
  · exact first_finite d c
  · exact second_finite d c
  · let : Subsingleton (totalHomology (X := X) (n + 3)) :=
      ModuleCat.isZero_iff_subsingleton.mp (total_higher_isZero d c n)
    infer_instance

def singularEuler (d : RationalNativeGraph.Data X V J) (c : Attachment X d.carrier) : ℤ :=
  letI := total_finite d c 0
  letI := total_finite d c 1
  letI := total_finite d c 2
  (Module.finrank ℚ (totalHomology (X := X) 0) : ℤ) -
    Module.finrank ℚ (totalHomology (X := X) 1) + Module.finrank ℚ (totalHomology (X := X) 2)

lemma pieces_finrank (n : ℕ) : Module.finrank ℚ (piecesHomology c n) =
    Module.finrank ℚ (RationalHomology.group d.carrier n) + if n = 0 then 1 else 0 := by
  let := near_finite d c n
  let := cell_finite c n
  rw [(ModuleCat.biprodIsoProd _ _).toLinearEquiv.finrank_eq, Module.finrank_prod,
    (nearHomologyIso c n).toLinearEquiv.finrank_eq, cell_finrank]

theorem euler_identity : singularEuler d c =
    (Module.finrank ℚ (RationalHomology.group d.carrier 0) : ℤ) -
      Module.finrank ℚ (RationalHomology.group d.carrier 1) + 1 := by
  let Y : Fin 7 → ModuleCat ℚ := ![totalHomology (X := X) 2, overlapHomology c 1,
    piecesHomology c 1, totalHomology (X := X) 1, overlapHomology c 0,
    piecesHomology c 0, totalHomology (X := X) 0]
  let maps : (i : Fin 6) → Y i.castSucc ⟶ Y i.succ := fun
    | ⟨0, _⟩ => connecting (TopCat.of X) (neighborhood c) (openCell c) (cover c) 1
    | ⟨1, _⟩ => leftMap (TopCat.of X) (neighborhood c) (openCell c) 1
    | ⟨2, _⟩ => sumMap (TopCat.of X) (neighborhood c) (openCell c) (cover c) 1
    | ⟨3, _⟩ => connecting (TopCat.of X) (neighborhood c) (openCell c) (cover c) 0
    | ⟨4, _⟩ => leftMap (TopCat.of X) (neighborhood c) (openCell c) 0
    | ⟨5, _⟩ => sumMap (TopCat.of X) (neighborhood c) (openCell c) (cover c) 0
    | ⟨n + 6, h⟩ => False.elim (by omega)
  let : ∀ i : Fin 7, Module.Finite ℚ (Y i) := fun i => by
    fin_cases i
    · exact second_finite d c
    · exact overlap_finite c 1
    · exact pieces_finite d c 1
    · exact first_finite d c
    · exact overlap_finite c 0
    · exact pieces_finite d c 0
    · exact zero_finite d c
  have hi : Function.Injective (maps 0).hom :=
    (ModuleCat.mono_iff_injective _).mp (second_mono d c)
  have hs : Function.Surjective (maps (Fin.last 5)).hom := by
    change Function.Surjective
      (sumMap (TopCat.of X) (neighborhood c) (openCell c) (cover c) 0).hom
    have := sumMap_zero_epi (TopCat.of X) (neighborhood c) (openCell c) (cover c)
    exact (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hex (i : Fin 5) : Function.Exact (maps i.castSucc).hom (maps i.succ).hom := by
    fin_cases i
    · exact LinearMap.exact_iff.mpr
        (exact_left (TopCat.of X) (neighborhood c) (openCell c)
          (cover c) 1).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_middle (TopCat.of X) (neighborhood c) (openCell c)
          (cover c) 1).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_right (TopCat.of X) (neighborhood c) (openCell c)
          (cover c) 0).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_left (TopCat.of X) (neighborhood c) (openCell c)
          (cover c) 0).moduleCat_range_eq_ker.symm
    · exact LinearMap.exact_iff.mpr
        (exact_middle (TopCat.of X) (neighborhood c) (openCell c)
          (cover c) 0).moduleCat_range_eq_ker.symm
  have he := Module.sum_neg_one_pow_finrank_eq_zero_of_exact (k := ℚ)
    (fun i : Fin 7 => (Y i : Type)) (fun i => (maps i).hom) hi hex hs
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ] at he
  norm_num only at he
  simp only [one_mul, neg_one_mul, add_zero] at he
  change (Module.finrank ℚ (totalHomology (X := X) 2) : ℤ) +
    (-(Module.finrank ℚ (overlapHomology c 1) : ℤ) +
      ((Module.finrank ℚ (piecesHomology c 1) : ℤ) +
        (-(Module.finrank ℚ (totalHomology (X := X) 1) : ℤ) +
          ((Module.finrank ℚ (overlapHomology c 0) : ℤ) +
            (-(Module.finrank ℚ (piecesHomology c 0) : ℤ) +
              (Module.finrank ℚ (totalHomology (X := X) 0) : ℤ)))))) = 0 at he
  rw [overlap_finrank, overlap_finrank, pieces_finrank, pieces_finrank] at he
  norm_num at he
  dsimp only [singularEuler]
  omega

theorem euler_counts : singularEuler d c = (Nat.card V : ℤ) - Nat.card J + 1 := by
  rw [euler_identity, RationalNativeGraph.euler_identity d]

end Graph

end WP.Topology.RationalSingleDisk
