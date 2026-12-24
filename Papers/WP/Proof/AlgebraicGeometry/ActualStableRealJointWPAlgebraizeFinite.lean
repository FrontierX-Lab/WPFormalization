import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeClosed

/-! Comparison of regular sections with analytic functions on a smooth compact curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation

open TopologicalSpace Order

attribute [local instance 30] specializationOrder

theorem curve_coheight_le_one {Y : Scheme.{0}}
    (hDim : topologicalKrullDim Y ≤ 1) (x : Y) : coheight x ≤ 1 := by
  have h := coheight_le_krullDim x
  rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥Y))] at h
  exact WithBot.coe_le_coe.mp (h.trans hDim)

theorem curve_coheight_eq_one_of_not_generic {Y : Scheme.{0}} [IrreducibleSpace ↥Y]
    (hDim : topologicalKrullDim Y ≤ 1) {x : Y} (hx : x ≠ genericPoint ↥Y) : coheight x = 1 := by
  have hLt : x < genericPoint ↥Y := lt_of_le_of_ne (genericPoint_specializes x) hx
  have hpos := coheight_strictAnti hLt
    ((curve_coheight_le_one hDim _).trans_lt (by norm_num : (1 : ℕ∞) < ⊤))
  exact le_antisymm (curve_coheight_le_one hDim x)
    (Order.one_le_iff_pos.mpr (zero_le.trans_lt hpos))

theorem curve_isClosed_singleton_of_not_generic {Y : Scheme.{0}} [IrreducibleSpace ↥Y]
    (hDim : topologicalKrullDim Y ≤ 1) {x : Y} (hx : x ≠ genericPoint ↥Y) :
    IsClosed ({x} : Set Y) := by
  apply closure_eq_iff_isClosed.mp
  apply Set.Subset.antisymm _ subset_closure
  intro y hy
  have hyx : y ≤ x := specializes_iff_mem_closure.mpr hy
  have hEqual : y = x := by
    by_contra h
    have hl := coheight_strictAnti (lt_of_le_of_ne hyx h)
      ((curve_coheight_le_one hDim x).trans_lt (by norm_num : (1 : ℕ∞) < ⊤))
    rw [curve_coheight_eq_one_of_not_generic hDim hx] at hl
    exact (not_lt_of_ge (curve_coheight_le_one hDim y)) hl
  exact Set.mem_singleton_iff.mpr hEqual

theorem finite_closed {Y : Scheme.{0}}
    [IrreducibleSpace ↥Y] [NoetherianSpace ↥Y] (hDim : topologicalKrullDim Y ≤ 1)
    {Z : Set Y} (hClosed : IsClosed Z) (hProper : Z ≠ Set.univ) : Z.Finite := by
  let : QuasiSober Z := (Topology.IsClosedEmbedding.subtypeVal hClosed).quasiSober
  have hf := NoetherianSpace.finite_coheight_one_of_closure_ne_univ
    (show closure Z ≠ Set.univ by rwa [hClosed.closure_eq])
  refine hf.subset fun x hx => ⟨hx, curve_coheight_eq_one_of_not_generic hDim ?_⟩
  rintro rfl
  apply hProper
  exact Set.eq_univ_of_univ_subset (by
    rw [← genericPoint_closure ↥Y]
    exact closure_minimal (Set.singleton_subset_iff.mpr hx) hClosed)


variable {U : C.prestable.curve.Opens}

theorem complement (hU : (U : Set (X)).Nonempty) :
    ((U : Set (X))ᶜ).Finite ∧ ∀ y ∉ U, IsClosed ({y} : Set (X)) := by
  let _ := Moving.integral C
  let _ := Deligne.Split.stable_noetherian C
  have hd := (Deligne.Split.stable_fibre C).dimension.le
  have hn : (U : Set (X))ᶜ ≠ Set.univ := by
    obtain ⟨x,hx⟩ := hU
    intro h
    exact (Set.eq_univ_iff_forall.mp h x) hx
  refine ⟨finite_closed hd U.isOpen.isClosed_compl hn,fun y hy =>
    curve_isClosed_singleton_of_not_generic hd ?_⟩
  intro h
  apply hn
  apply Set.eq_univ_of_univ_subset
  rw [← genericPoint_closure ↥(X),← h]
  exact closure_minimal (Set.singleton_subset_iff.mpr hy) U.isOpen.isClosed_compl

theorem exceptional (hr : 2 < 2 * g + n) (hU : (U : Set (X)).Nonempty) :
    {x : Surface hr C | site x ∉ U}.Finite :=
  (complement hU).1.preimage site_injective.injOn

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
