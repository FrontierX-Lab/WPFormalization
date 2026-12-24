import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealReductionChart

/-! The valuative existence condition implies compactness in the orbit topology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

open Filter ComplexEtale.Ultra
local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {d : ℕ} (P : Pieces (families hr) d)

theorem compact_of_germs
    (h : ∀ l : Ultrafilter P.Orbits, Extension g n ↥(Ultra.finite l) (FieldOf l)) :
    CompactSpace P.Orbits := by
  apply compact_of_change hr P
  intro l i a
  obtain ⟨j,b,s,hs,he⟩ := converges_after_change hr l (h l) i a
  refine ⟨j,b,s,hs,?_⟩
  filter_upwards [he] with x hx
  obtain ⟨y, hy⟩ := P.orbit_surjective (P.ofAffine i (a x))
  have h' := (P.ofAffine_eq i (a x) y).mp hy.symm
  exact ((P.ofAffine_eq j (b x) y).mpr ⟨inv hx.some ≫ h'.some⟩).trans hy

def Valuative (g n : ℕ) : Prop :=
  ∀ (V L : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
    [Field L] [Algebra V L] [IsFractionRing V L] [IsAlgClosed L], Extension g n V L

theorem compact_of_valuative (h : Valuative g n) : CompactSpace P.Orbits :=
  compact_of_germs hr P fun l => h ↥(Ultra.finite l) (FieldOf l)


end WP.AlgebraicGeometry.MarkedCurves.StableReal
