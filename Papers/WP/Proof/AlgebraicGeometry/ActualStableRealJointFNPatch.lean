import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNSymplectic

/-! Selecting disjoint chart patches while retaining all physical lifts of every patch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

variable {d : ℕ} {Q : Type} {p π : RealModel d → Q} {D : Set (RealModel d)}
local notation "E" => RealModel d

theorem split_patches {A : Type*} [Nonempty A] (site : A → Set E)
    (K : Set E) (hm : MeasurableSet K) (hc : ∀ y ∈ K, ∃ a, site a ∈ 𝓝 y) :
    ∃ (f : ℕ → A) (S : ℕ → Set E), (∀ j, MeasurableSet (S j)) ∧
      (∀ j, S j ⊆ site (f j)) ∧
      (∀ {i j}, i ≠ j → Disjoint (S i) (S j)) ∧ (⋃ j, S j) = K := by
  have h : K ⊆ ⋃ a, interior (site a) := by
    intro y hy
    obtain ⟨a,ha⟩ := hc y hy
    exact mem_iUnion.mpr ⟨a,mem_interior_iff_mem_nhds.mpr ha⟩
  obtain ⟨f,hf⟩ := (HereditarilyLindelofSpace.isLindelof K).indexed_countable_subcover
    (fun a => interior (site a)) (fun _ => isOpen_interior) h
  let S (j : ℕ) := K ∩ interior (site (f j))
  refine ⟨f,disjointed S,MeasurableSet.disjointed
    (fun _ => hm.inter isOpen_interior.measurableSet),fun j => ?_,?_,?_⟩
  · exact (disjointed_subset S j).trans (inter_subset_right.trans interior_subset)
  · intro i j hij
    exact disjoint_disjointed S hij
  rw [iUnion_disjointed]
  exact (show (⋃ j, K ∩ interior (site (f j))) = K by
    rw [← inter_iUnion,inter_eq_self_of_subset_left hf])

namespace Branch

variable (B : Branch D p π)

def cut {U : Set E} (hU : MeasurableSet U) : Branch D p π where
  source := B.source ∩ B.lift ⁻¹' U
  inside := fun _ hx => B.inside hx.1
  measurable := by
    have h := (measurableEmbedding_of_fderivWithin B.measurable B.smooth B.inj).measurable hU
    have h' := (MeasurableEmbedding.subtype_coe B.measurable).measurableSet_image.mpr h
    convert h' using 1
    ext x
    constructor
    · exact fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.2,hy⟩
  lift := B.lift
  deriv := B.deriv
  smooth := fun x hx => (B.smooth x hx.1).mono inter_subset_left
  inj := B.inj.mono inter_subset_left
  projects := fun x hx => B.projects x hx.1

theorem cut_target {U : Set E} (hU : MeasurableSet U) (hs : U ⊆ B.target) :
    (B.cut hU).target = U := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.2
  intro hy
  obtain ⟨x,hx,rfl⟩ := hs hy
  exact ⟨x,⟨hx,hy⟩,rfl⟩

end Branch

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
