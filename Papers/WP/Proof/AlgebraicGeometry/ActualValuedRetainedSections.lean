import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealReductionChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedChartTest

/-! Extending retained and omitted markings on a fixed proper model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

variable {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field L] [Algebra V L] [IsFractionRing V L] {g n m : ℕ}

local notation "k" => Spec (CommRingCat.of L)
local notation "S" => Spec (CommRingCat.of V)
local notation "η" => Spec.algebraMap V L

variable {X : Scheme.{0}}

/-- Properness extends a generic section uniquely, even over a valuation
ring with no discrete or Noetherian assumption. -/
theorem proper_section (p : X ⟶ S) [IsProper p] (t : k ⟶ X) (ht : t ≫ p = η) :
    ∃! a : S ⟶ X, a ≫ p = 𝟙 _ ∧ η ≫ a = t := by
  let Q : ValuativeCommSq p :=
    { R := V, «K» := L, i₁ := t, i₂ := 𝟙 _, commSq := ⟨ht.trans (Category.comp_id _).symm⟩ }
  have hp : IsProper p := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  have hv : ValuativeCriterion p := hp.1.1.1
  obtain ⟨u⟩ := hv Q
  obtain ⟨a,ha,ha'⟩ := (hv.existence Q).exists_lift
  refine ⟨a,⟨ha',ha⟩,?_⟩
  rintro b ⟨hb,hb'⟩
  let c : Q.commSq.LiftStruct := ⟨a,ha,ha'⟩
  let d : Q.commSq.LiftStruct := ⟨b,hb',hb⟩
  exact congrArg (fun z : Q.commSq.LiftStruct => z.l) ((u.uniq d).trans (u.uniq c).symm)

variable (i : Fin m ↪ Fin n) (F : StableMarkedCurveFamily (Spec (CommRingCat.of L)) g n)
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g m)

/-- A model for selected markings induces canonical sections for every
original label. The selected sections are unchanged on the whole base. -/
theorem retained_sections (h : SelectedChart.StaysStable i F)
    (w : actualStableSelectedMarks i F h ⟶ cartesianStableFamily E η) :
    ∃ s : Fin n → (S ⟶ E.prestable.curve), (∀ t, s t ≫ E.prestable.projection = 𝟙 _) ∧
      (∀ t, η ≫ s t = F.prestable.marks t ≫ w.iso.hom ≫ pullback.fst E.prestable.projection η) ∧
      ∀ u, s (i u) = E.prestable.marks u := by
  let p := E.prestable.projection
  let u := w.iso.hom
  have he : u ≫ pullback.snd p η = F.prestable.projection := w.hom_over
  let t (j : Fin n) := F.prestable.marks j ≫ u ≫ pullback.fst p η
  have ht (j : Fin n) : t j ≫ p = η := by
    rw [show t j = _ from rfl, Category.assoc, Category.assoc, pullback.condition,
      ← Category.assoc u, he, ← Category.assoc, F.prestable.section_eq, Category.id_comp]
  let : IsProper p := E.prestable.proper
  have hu (j : Fin n) := proper_section p (t j) (ht j)
  choose s hs using fun j => (hu j).exists
  refine ⟨s,fun j => (hs j).1,fun j => (hs j).2,?_⟩
  intro j
  apply (hu _).unique (hs _)
  refine ⟨E.prestable.section_eq j,?_⟩
  have hm : F.prestable.marks (i j) ≫ u = (cartesianStableFamily E η).prestable.marks j :=
    w.marks j
  change η ≫ E.prestable.marks j = F.prestable.marks (i j) ≫ u ≫ pullback.fst p η
  rw [← Category.assoc,hm]
  exact (cartesianMarks_fst p η E.prestable.marks E.prestable.section_eq j).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal
