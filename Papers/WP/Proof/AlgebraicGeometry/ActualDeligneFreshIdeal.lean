import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneDivisorTransfer
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshDivisor

/-! The marked ideal maps to the old divisor and to the new section with complementary supports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

namespace Fresh

variable {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

abbrev full := (actualStableMarkingDivisorIdeal F).subschemeι

abbrev retained (h : HasFiniteGeometricAutomorphisms
    (actualPrestableSelectedMarks Fin.castSuccEmb F)) := (previous F h).subschemeι

theorem retained_le : (full F).ker ≤ (retained F h).ker := by
  rw [full, retained, ker_subschemeι, ker_subschemeι]
  exact divisor_le F h

theorem last_le : (full F).ker ≤ (last F).ker := by
  rw [full, ker_subschemeι, actualStableMarkingDivisorIdeal_eq_iInf]
  exact iInf_le _ (Fin.last n)

def retainedMap (h : HasFiniteGeometricAutomorphisms
    (actualPrestableSelectedMarks Fin.castSuccEmb F)) :
    actualStableMarkingIdealModule F ⟶ actualStableMarkingIdealModule (old F h) :=
  Divisor.mapIdeal (retained_le F h)

def lastMap : actualStableMarkingIdealModule F ⟶ ideal (last F) :=
  Divisor.mapIdeal (last_le F)

theorem product : (full F).ker = (retained F h).ker * (last F).ker := by
  rw [full, retained, ker_subschemeι, ker_subschemeι, sum_divisor F h]

theorem retainedMap_iso {Y : Scheme.{0}} (f : Y ⟶ F.prestable.curve)
    (hf : Disjoint (Set.range f) (Set.range (last F))) :
    IsIso ((Scheme.Modules.pullback f).map (retainedMap F h)) :=
  Divisor.pull_off (retained_le F h) (last F) (product F h) f hf

theorem lastMap_iso {Y : Scheme.{0}} (f : Y ⟶ F.prestable.curve)
    (hf : Disjoint (Set.range f) (Set.range (retained F h))) :
    IsIso ((Scheme.Modules.pullback f).map (lastMap F)) :=
  Divisor.pull_off (last_le F) (retained F h) ((product F h).trans (mul_comm _ _)) f hf

/-- Reading the total marked ideal at the fresh section gives its actual cotangent. -/
def cotangent (h : HasFiniteGeometricAutomorphisms
    (actualPrestableSelectedMarks Fin.castSuccEmb F)) :
    (Scheme.Modules.pullback (last F)).obj (actualStableMarkingIdealModule F) ≅
      markedCotangent F (Fin.last n) := by
  let _ := lastMap_iso F h (last F) (last_disjoint F h)
  exact asIso ((Scheme.Modules.pullback (last F)).map (lastMap F))

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
