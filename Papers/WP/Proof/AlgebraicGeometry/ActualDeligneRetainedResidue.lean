import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedAddition
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueNatural

/-! Canonical residue at every marked point, including contracted tails. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open Scheme.IdealSheafData WP.Geometry.SectionConormal.Comparison Sections

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "I" => actualStableMarkingIdealModule
local notation "d" => Adjunction.marked
local notation "s₀" => Adjunction.scalarEnd

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt R) g (n + 1)) (k : Fin (n + 1))

local notation "σ" => sectionAt F k

private theorem off_product {X : Scheme.{0}} {ι : Type} (J : ι → X.IdealSheafData)
    (x : X) (hx : ∀ i, x ∉ (J i).support) (s : Finset ι) :
    x ∉ (∏ i ∈ s, J i).support := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Set.notMem_empty x
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, support_mul]
    exact fun h' => Or.elim h' (hx i) ih

theorem section_disjoint :
    Disjoint (Set.range σ) (Set.range (oldSub F k)) := by
  rw [oldSub,range_subschemeι]
  apply Set.disjoint_left.mpr
  intro x hx
  apply off_product (fun i : Fin n => (F.prestable.marks (k.succAbove i)).ker) x
  intro i
  let _ := stableMarked_section_isClosedImmersion F (k.succAbove i)
  change x ∉ ((F.prestable.marks (k.succAbove i)).ker.support : Set F.prestable.curve)
  rw [Scheme.Hom.support_ker,
    (F.prestable.marks (k.succAbove i)).isClosedEmbedding.isClosed_range.closure_eq]
  exact Set.disjoint_left.mp (F.prestable.disjoint (Fin.succAbove_ne k i).symm) hx

theorem section_le : (Fresh.full F).ker ≤ (σ).ker := by
  rw [Fresh.full, ker_subschemeι, actualStableMarkingDivisorIdeal_eq_iInf]
  exact iInf_le _ k

def sectionMap : I F ⟶ ideal σ :=
  Divisor.mapIdeal (section_le F k)

theorem sectionMap_iso :
    IsIso ((Scheme.Modules.pullback σ).map (sectionMap F k)) := by
  refine Divisor.pull_off (section_le F k) (oldSub F k) ?_ σ (section_disjoint F k)
  rw [Fresh.full,oldSub,ker_subschemeι,ker_subschemeι,sum_divisor,mul_comm]

def cotangent : (Scheme.Modules.pullback σ).obj (I F) ≅ markedCotangent F k := by
  let _ := sectionMap_iso F k
  exact asIso ((Scheme.Modules.pullback σ).map (sectionMap F k))

def residueUnit : (Scheme.Modules.pullback σ).obj (L F) ≅ unit (pt R) := by
  let _ := actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base F σ (K F)
  exact asIso (comparison σ (I F) (K F)) ≪≫
    homIso _ (cotangent F k) (d F k).symm ≪≫ s₀ F k

theorem residue_presentation :
    (residueUnit F k).hom =
      transport σ (cotangent F k) (d F k).symm ≫ (s₀ F k).hom :=
  (Category.assoc _ _ _).symm

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
