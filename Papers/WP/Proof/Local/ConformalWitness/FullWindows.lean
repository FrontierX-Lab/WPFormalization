import Papers.WP.Proof.Local.ConformalWitness.TuplePatterns
import Papers.WP.Proof.Local.FullWindowGroups.Equivalence

/-! Actual finite witnesses in the SAME closed discrete torsion-free PSL
subgroup are exhausted by its FULL displacement windows, not primitive atoms. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.WindowGroup

/-- A literal geometric tuple in the original actual subgroup. -/
def groupHasTuple (j : ℕ) (P : Set (Fin j → PSL2)) (Gamma : SurfaceGroup) : Prop :=
  ∃ a : Fin j → PSL2, (∀ i, a i ∈ Gamma.val.group) ∧ a ∈ P

/-- One common finite displacement window contains every member of the
witness. This includes the empty tuple, identity and arbitrary powers. -/
theorem groupHasTuple_iff_exists_window (j : ℕ) (P : Set (Fin j → PSL2))
    (Gamma : SurfaceGroup) :
    groupHasTuple j P Gamma ↔ ∃ n : ℕ, hasTuple j P (actualFullWindow Gamma n) := by
  constructor
  · rintro ⟨a, ha, hP⟩
    choose k hk using (fun i : Fin j => exists_nat_ge (displacement (a i)))
    let n := Finset.univ.sup k
    refine ⟨n, a, ?_, hP⟩
    intro i
    apply (mem_actualFullWindow Gamma n (a i)).mpr
    refine ⟨ha i, (hk i).trans ?_⟩
    exact_mod_cast (Finset.le_sup (f := k) (Finset.mem_univ i))
  · rintro ⟨n, a, ha, hP⟩
    exact ⟨a, fun i => ((mem_actualFullWindow Gamma n (a i)).mp (ha i)).1, hP⟩

theorem groupHasTuple_eq_iUnion (j : ℕ) (P : Set (Fin j → PSL2)) :
    {Gamma : SurfaceGroup | groupHasTuple j P Gamma} =
      ⋃ n : ℕ, (fun Gamma => actualFullWindow Gamma n) ⁻¹' {q | hasTuple j P q} := by
  ext Gamma
  simp only [mem_ofPred_eq, mem_iUnion, mem_preimage,
    groupHasTuple_iff_exists_window]

theorem measurableSet_groupHasTuple (j : ℕ) (P : Set (Fin j → PSL2))
    (hP : MeasurableSet P) : MeasurableSet {Gamma : SurfaceGroup | groupHasTuple j P Gamma} := by
  rw [groupHasTuple_eq_iUnion]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_hasTuple j P hP).preimage (measurable_actual_full_window n)

/-- The same witness in the reconstructed group is detected by the ORIGINAL
compatible windows, not by a separately chosen collection of representatives. -/
theorem reconstructed_groupHasTuple_iff (j : ℕ) (P : Set (Fin j → PSL2))
    (W : ValidWindows) :
    groupHasTuple j P (surfaceMap W) ↔ ∃ n : ℕ, hasTuple j P (W.val n) := by
  rw [groupHasTuple_iff_exists_window]
  have he := congrArg Subtype.val (actual_windows_of_reconstructed W)
  have hn : ∀ n, actualFullWindow (surfaceMap W) n = W.val n := fun n => congrFun he n
  simp only [hn]

/-- A countable list of finite geometric screens is a Borel event in the
actual group. No assertion about Borelness of the whole valid-window locus
or standard Borelness is assumed. -/
theorem measurableSet_exists_screen (j : ℕ) (P : ℕ → Set (Fin j → PSL2))
    (hP : ∀ m, MeasurableSet (P m)) :
    MeasurableSet {Gamma : SurfaceGroup | ∃ m, groupHasTuple j (P m) Gamma} := by
  have he : {Gamma : SurfaceGroup | ∃ m, groupHasTuple j (P m) Gamma} =
      ⋃ m : ℕ, {Gamma | groupHasTuple j (P m) Gamma} := by
    ext Gamma
    simp only [mem_ofPred_eq, mem_iUnion]
  rw [he]
  exact MeasurableSet.iUnion fun m => measurableSet_groupHasTuple j (P m) (hP m)

end WP.V5.Local.ConformalWitness
