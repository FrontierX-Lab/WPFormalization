import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkLift

/-! A valuative extension for unpointed stable curves gives one for a mark at any point. -/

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


include hr in
theorem extension_chart {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Algebra ℂ V] [Field L] [Algebra V L] [IsFractionRing V L] [IsAlgClosed L]
    (h : Extension g n V L) (D : StableMarkedCurveFamily (pt L) g n) :
    ∃ (j : Charts hr) (s : pt V ⟶ (families hr j).base),
      s ≫ (families hr j).ground = Spec.algebraMap ℂ V ∧
      Nonempty (D ⟶ cartesianStableFamily (families hr j).family (Spec.algebraMap V L ≫ s)) := by
  obtain ⟨B,⟨a⟩⟩ := h D
  obtain ⟨j,s,hs,⟨b⟩⟩ := AtlasAt.valuation_model L (covers hr (Spec.algebraMap ℂ V) B)
  exact ⟨j,s,hs,⟨a ≫ (cartesianStableFamilyFunctor (Spec.algebraMap V L)).map b ≫
    ((cartesianStableFamilyComposition s (Spec.algebraMap V L)).app (families hr j).family).hom⟩⟩

theorem one_mark_extension (h : 2 < 2 * g) {V L : Type}
    [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
    [Field L] [Algebra V L] [IsFractionRing V L] [IsAlgClosed L]
    (a : Extension g 0 V L) : Extension g 1 V L := by
  intro F
  let X := fieldObject (Spec.algebraMap V L ≫ Spec.algebraMap ℂ V) F
  let Z := (forgetPoint h).obj X
  have h0 : 2 < 2 * g + 0 := h
  obtain ⟨j,s,hs,⟨w⟩⟩ := extension_chart h0 a Z.family
  exact extend_one_mark h (Spec.algebraMap ℂ V) F (families h0 j) s hs w

theorem one_mark_valuative (h : 2 < 2 * g) (a : Valuative g 0) : Valuative g 1 := by
  intro V L _ _ _ _ _ _ _ _
  exact one_mark_extension h (a V L)


end WP.AlgebraicGeometry.MarkedCurves.StableReal
