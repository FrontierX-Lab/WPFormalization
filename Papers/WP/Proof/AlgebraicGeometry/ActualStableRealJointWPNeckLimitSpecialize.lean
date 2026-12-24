import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSparseBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinLineOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableSeparate

/-! An ordinary specialization along a convergent smooth chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

open Metric
variable {R : Type} [CommRing R]
open WP.Geometry WP.AlgebraicGeometry.CurveGenus

theorem specialize_regular [IsAffine S] [IsLocallyNoetherian S] (x : Point F.prestable.curve)
    [IsClosedImmersion (x ≫ p)] (hs : x o ∈ (p).smoothLocus)
    (ho : ∀ i, x ≠ (x ≫ p) ≫ F.prestable.marks i)
    {I : Type} (l : Ultrafilter I) {u : I → Point S} (hu : PointLimit u (l : Filter I) (x ≫ p)) :
    ∃ b : I → Point F.prestable.curve, Brody.Converges b (l : Filter I) x ∧
      ∀ᶠ j in (l : Filter I), b j ≫ p = u j ∧ ∀ t, b j ≠ u j ≫ F.prestable.marks t := by
  obtain ⟨A,R,j,m,N,v,hj,hN,hv,hm,he,_⟩ := line_open F x hs
  have h : m ≫ j ≫ p = x ≫ p := by rw [← Category.assoc,hm]
  let _ : IsClosedImmersion (m ≫ j ≫ p) := h.symm ▸ inferInstanceAs (IsClosedImmersion (x ≫ p))
  have ha := avoid_section F j m (by rw [h,hm]; exact ho)
  obtain ⟨B,hB,h₁,_⟩ := affine_branch N m
  obtain ⟨D,hD,h₂,_⟩ := affine_branch v ((m ≫ N) ≫ foot R)
  have hw : ((m ≫ N) ≫ foot R) ≫ v = x ≫ p := by simp only [Category.assoc,← h,he]
  rw [hw] at hD h₂
  have hd := (here h₂).2.1
  rw [hD] at hd
  have hc := (here h₁).2.1
  rw [hB] at hc
  let W (i : I) := graph (D (u i)) (coordinate (m ≫ N))
  have hl : PointLimit W (l : Filter I) (m ≫ N) := by
    have hh := graph_limit (tendsto_around.mp ((tendsto_around.mpr hd).comp
      (tendsto_around.mpr hu))) (tendsto_const_nhds (x := coordinate (m ≫ N)))
    rwa [graph_center] at hh
  have ht := tendsto_around.mp ((tendsto_around.mpr hc).comp (tendsto_around.mpr hl))
  refine ⟨fun i => B (W i) ≫ j,⟨_,inferInstance,j,_,m,ht,hm,.of_forall fun _ => rfl⟩,?_⟩
  filter_upwards [(tendsto_around.mpr ht).eventually ha,(tendsto_around.mpr hl).eventually h₁,
    (tendsto_around.mpr hu).eventually h₂] with i ha' h₁' h₂'
  have he' : B (W i) ≫ j ≫ p = u i := by
    rw [he,← Category.assoc,h₁'.1,← Category.assoc,show W i ≫ foot R = D (u i) from
      graph_foot _ _,h₂'.1]
  exact ⟨(Category.assoc _ _ _).trans he',by rw [← he']; exact ha'⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
