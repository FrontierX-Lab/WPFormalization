import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkPair

/-! Analytic lifts of the two marked sections into the same relative disk. -/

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



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem analytic_open_lift [IsAffine S] (j : Z ⟶ S) [IsOpenImmersion j]
    {s : E → Point S} {x : E} (hs : AnalyticPoints s x)
    (m : Point Z) (hm : m ≫ j = s x) :
    ∃ b : E → Point Z, AnalyticPoints b x ∧ ∀ᶠ y in 𝓝 x, b y ≫ j = s y := by
  have h : s x o ∈ j.opensRange := by rw [← hm]; exact ⟨_,rfl⟩
  obtain ⟨r,hr,hx⟩ := (isAffineOpen_top S).exists_basicOpen_le
    (V := j.opensRange) ⟨_,h⟩ (by simp)
  let U := (isAffineOpen_top S).basicOpen r
  obtain ⟨z,hz⟩ := lift_affine_open (s := s x) U hx
  have ht : Set.range U.fromSpec ⊆ Set.range j := by rw [U.range_fromSpec]; exact hr
  let u := IsOpenImmersion.lift j U.fromSpec ht
  obtain ⟨b,hb⟩ := affine_lift U.fromSpec hs hz
  refine ⟨fun y => b y ≫ u,hb.analytic.comp u,?_⟩
  filter_upwards [hb.projects] with y hy
  rw [Category.assoc,show u ≫ j = U.fromSpec from IsOpenImmersion.lift_fac _ _ _,hy]

theorem analytic_pair_lift [IsAffine S] (j : Z ⟶ W) [IsOpenImmersion j] (a : S ⟶ W)
    {s : E → Point S} {x : E} (hs : AnalyticPoints s x)
    (m : Point Z) (hm : m ≫ j = s x ≫ a) :
    ∃ b : E → Point Z, AnalyticPoints b x ∧ ∀ᶠ y in 𝓝 x, b y ≫ j = s y ≫ a := by
  obtain ⟨b,hb,he⟩ := analytic_open_lift (pullback.snd j a) hs
    (pullback.lift m (s x) hm) (pullback.lift_snd _ _ _)
  refine ⟨_,hb.comp (pullback.fst j a),?_⟩
  filter_upwards [he] with y hy
  rw [Category.assoc,pullback.condition,← Category.assoc,hy]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
