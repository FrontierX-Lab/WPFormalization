import Papers.WP.Proof.Local.RankTwo.HomologyCoordinates
import Papers.WP.Proof.Topology.CoreGenerator.Algebra
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! A genuine two-generator group with a two-dimensional rational loop
image has an integral marking on its own abelianization. -/

noncomputable section

open Set
namespace WP.V5.Local.RankTwo

open WP.V5.Stage1.CoreGenerator

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℚ V]

private def twoGeneratorCoordinates (a b : G) :
    Multiplicative (ℤ × ℤ) →* Abelianization G where
  toFun x := Abelianization.of a ^ x.toAdd.1 * Abelianization.of b ^ x.toAdd.2
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul,Prod.fst_add,Prod.snd_add,zpow_add]
    ac_rfl

private theorem coordinates_zero (a b : G) :
    twoGeneratorCoordinates a b (Multiplicative.ofAdd (1,0)) = Abelianization.of a := by
  simp [twoGeneratorCoordinates]

private theorem coordinates_one (a b : G) :
    twoGeneratorCoordinates a b (Multiplicative.ofAdd (0,1)) = Abelianization.of b := by
  simp [twoGeneratorCoordinates]

private theorem twoGeneratorCoordinates_surjective (a b : G)
    (hgen : Subgroup.closure ({a,b} : Set G) = ⊤) :
    Function.Surjective (twoGeneratorCoordinates a b) := by
  let h := twoGeneratorCoordinates a b
  have hFull : Subgroup.closure ({a,b} : Set G) ≤ h.range.comap Abelianization.of := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · rw [hx]
      exact ⟨Multiplicative.ofAdd (1,0),coordinates_zero a b⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨Multiplicative.ofAdd (0,1),coordinates_one a b⟩
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  exact hFull (hgen.symm ▸ show g ∈ (⊤ : Subgroup G) from trivial)

private theorem twoGenerator_coordinates_independent (a b : G)
    (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (f : G →* Multiplicative V)
    (hSpan : Submodule.span ℚ (range fun g => (f g).toAdd) = ⊤)
    (hDim : 2 ≤ Module.finrank ℚ V) :
    LinearIndependent ℚ ![(f a).toAdd,(f b).toAdd] := by
  classical
  let π (g : G) := (f g).toAdd
  let s : Finset G := {a,b}
  have hs : Subgroup.closure (s : Set G) = ⊤ := by simpa [s] using hgen
  have hI : π '' (s : Set G) = range (![π a,π b] : Fin 2 → V) := by
    rw [show (s : Set G) = {a,b} by simp [s],Set.image_pair]
    ext v
    refine ⟨?_ ,?_⟩
    · rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
  have hFull : Submodule.span ℚ (range (![π a,π b] : Fin 2 → V)) = ⊤ :=
    hI ▸ (generator_image_span f s hs).symm.trans hSpan
  exact linearIndependent_of_top_le_span_of_card_le_finrank (le_of_eq hFull.symm)
    (by simpa using hDim)

/-- Rank two in the rational image forces the actual two generation
classes to form an integral basis of the original abelianization. -/
theorem h1Marking_of_two_generator_rational_image (a b : G)
    (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (f : G →* Multiplicative V)
    (hSpan : Submodule.span ℚ (range fun g => (f g).toAdd) = ⊤)
    (hDim : 2 ≤ Module.finrank ℚ V) :
    ∃ e : H1Marking G, (e (Abelianization.of a)).toAdd = (1,0) ∧
      (e (Abelianization.of b)).toAdd = (0,1) := by
  let h := twoGeneratorCoordinates a b
  have hLI := twoGenerator_coordinates_independent a b hgen f hSpan hDim
  have hInj : Function.Injective h := (injective_iff_map_eq_one h).mpr (by
    intro x hx
    have he := congrArg (fun z => (Abelianization.lift f z).toAdd) hx
    change (Abelianization.lift f
      (Abelianization.of a ^ x.toAdd.1 * Abelianization.of b ^ x.toAdd.2)).toAdd =
        (Abelianization.lift f 1).toAdd at he
    simp only [map_mul,map_zpow,map_one,toAdd_mul,toAdd_zpow,toAdd_one,
      Abelianization.lift_apply_of] at he
    have hRel : ∑ i : Fin 2, (![x.toAdd.1,x.toAdd.2] i : ℚ) •
        (![ (f a).toAdd,(f b).toAdd ] : Fin 2 → V) i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_smul_eq_zsmul,he]
    have hZ := Fintype.linearIndependent_iff.mp hLI _ hRel
    change x.toAdd = (0,0)
    apply Prod.ext
    · exact_mod_cast hZ 0
    · exact_mod_cast hZ 1)
  let e := (MulEquiv.ofBijective h ⟨hInj,twoGeneratorCoordinates_surjective a b hgen⟩).symm
  refine ⟨e,?_ ,?_⟩
  · exact congrArg Multiplicative.toAdd
      ((congrArg e (coordinates_zero a b).symm).trans (e.apply_symm_apply _))
  · exact congrArg Multiplicative.toAdd
      ((congrArg e (coordinates_one a b).symm).trans (e.apply_symm_apply _))

end WP.V5.Local.RankTwo
