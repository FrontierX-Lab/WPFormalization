import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableTwoValues
/-! Two specializations in a family with a singular central curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Topology
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale Sheet Smoothing Forget.Fibre.Jet PencilSlice

local notation "o" => IsLocalRing.closedPoint ℂ
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {I : Type} {L : Filter I}


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

variable {S Z : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection
local notation "X" => F.prestable.curve

open TopologicalSpace WP.Geometry.Cohomology StableMarkedFamilyOver

theorem singular (v : Point S) (hn : ¬ Smooth (pullback.snd (p) v)) :
    ∃ x : Point (X), x ≫ p = v ∧ x o ∉ (p).smoothLocus := by
  let q := pullback.snd (p) v
  let _ : JacobsonSpace ↥(pullback (p) v) := LocallyOfFiniteType.jacobsonSpace q
  have h₁ : q.smoothLocus ≠ ⊤ := fun h => hn (Scheme.Hom.smoothLocus_eq_top_iff.mp h)
  have h₂ : ((q.smoothLocus : Set ↥(pullback (p) v))ᶜ).Nonempty := by
    by_contra h
    exact h₁ (top_unique fun t _ => Classical.byContradiction fun h' => h ⟨t,h'⟩)
  obtain ⟨z,hz,hc⟩ := nonempty_inter_closedPoints h₂
    q.smoothLocus.isOpen.isClosed_compl.isLocallyClosed
  let t := pointOfClosedPoint q z hc
  refine ⟨t ≫ pullback.fst _ _,?_,?_⟩
  · have ht : t ≫ q = 𝟙 _ := pointOfClosedPoint_comp q z hc
    rw [Category.assoc,pullback.condition,← Category.assoc,ht,Category.id_comp]
  · rw [Scheme.Hom.comp_apply,show t o = z from pointOfClosedPoint_apply q z hc o]
    intro h
    apply hz
    change z ∈ q.smoothLocus
    obtain ⟨W,j,hj,y,hy,hs⟩ := (Forget.Submersion.fibre_smooth_iff F v z).mpr h
    let _ : Smooth (j ≫ q) := SmoothOfRelativeDimension.smooth 1 (j ≫ q)
    rw [← hy]
    change y ∈ j ⁻¹ᵁ q.smoothLocus
    rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
    trivial

theorem away_marks [IsAffine Z] (j : Z ⟶ X) (x : Point Z)
    (hn : j (x o) ∉ (p).smoothLocus) :
    ∀ᶠ u in around x, ¬ retained F j u := by
  have h : ∀ᶠ u in around x, ∀ i, u ≫ j ≠ (u ≫ j ≫ p) ≫ F.prestable.marks i := by
    rw [eventually_all]
    intro i
    apply avoid_mark F j x i
    rintro ⟨y,hy⟩
    exact hn (hy ▸ mark_regular F i y)
  exact h.mono fun u hu ⟨i,he⟩ => hu i he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
