import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlainBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLimitSpecialize

/-! Vary an arbitrary ordinary plot from a central stable fiber. -/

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

theorem continue_plot [IsAffine S] [IsLocallyNoetherian S] {u : Point S}
    [IsClosedImmersion u] {a : ℂ → Point F.prestable.curve} {c : ℂ}
    (ha : Brody.Plot a c) (hf : ∀ w, a w ≫ p = u)
    (hs : a c o ∈ (p).smoothLocus) (ho : ∀ i, a c ≠ u ≫ F.prestable.marks i)
    {I : Type} {L : Filter I} {s : I → Point S} (hu : PointLimit s L u) :
    ∃ d : ℝ, 0 < d ∧ ∃ b : I → ℂ → Point F.prestable.curve,
      (∀ᶠ j in L, (∀ t, b j t ≫ p = s j) ∧ ∀ t ∈ ball c d,
        Brody.Plot (b j) t ∧ ∀ i, b j t ≠ s j ≫ F.prestable.marks i) ∧
      ∀ t ∈ ball c d, Brody.Converges (fun j => b j t) L (a t) := by
  obtain ⟨A,R,j,m,N,v,hj,hN,hv,hm,he,_⟩ := line_open F (a c) hs
  have h : m ≫ j ≫ p = u := by rw [← Category.assoc,hm,hf]
  let _ : IsClosedImmersion (m ≫ j ≫ p) := h.symm ▸ inferInstanceAs (IsClosedImmersion u)
  have hh := avoid_section F j m (by rw [h,hm]; exact ho)
  obtain ⟨b,hb,hb'⟩ := ha.lift j hm
  have hb₀ := (cancel_mono j).mp (hb'.self_of_nhds.trans hm.symm)
  have hb₁ : ∀ᶠ t in 𝓝 c, b t ≫ j ≫ p = m ≫ j ≫ p := by
    filter_upwards [hb'] with t ht
    rw [h,← Category.assoc,ht,hf]
  obtain ⟨d,hd,w,hw,hw'⟩ := continue_branch (j ≫ p) N v he m _
    hh (s := s) (L := L) (by rw [h]; exact hu) hb hb₀ hb₁
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (hb'.and (isOpen_ball.eventually_mem (mem_ball_self hd)))
  refine ⟨r,hr,fun i t => w i t ≫ j,?_,?_⟩
  · filter_upwards [hw] with i hi
    refine ⟨fun t => (Category.assoc _ _ _).trans (hi.1 t),?_⟩
    intro t ht
    obtain ⟨hw₀,hw₁⟩ := hi.2 t (hr' ht).2
    refine ⟨⟨_,inferInstance,j,w i,hw₀,Eventually.of_forall fun _ => rfl⟩,?_⟩
    rw [← hi.1 t]
    exact hw₁
  intro t ht
  exact ⟨_,inferInstance,j,_,_,hw' t (hr' ht).2,(hr' ht).1,Eventually.of_forall fun _ => rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
