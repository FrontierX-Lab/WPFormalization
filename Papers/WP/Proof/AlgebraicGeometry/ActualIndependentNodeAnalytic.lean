import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeParameter

/-! Every obstructed dual tangent detects an analytic discriminant function on this chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)


open Filter Forget.Fibre
open scoped _root_.Topology
local notation "o" => IsLocalRing.closedPoint ℂ

variable {S : Scheme.{0}} [IsAffine S] {g n d : ℕ}
  (F : StableMarkedCurveFamily S g n) {s : Model d → Point S} {x : Model d}
  (hs : AnalyticPoints s x)
local notation "p" => F.prestable.projection

def liftable (y : k ⟶ F.prestable.curve) (v : Model d) : Prop :=
  ∃ w : D ⟶ F.prestable.curve, red ≫ w = y ∧ w ≫ p = Jet.point hs v

theorem function_of_obstruction (y : k ⟶ F.prestable.curve) (he : y ≫ p = s x)
    (v₀ : Model d) (hn : ¬ liftable F hs y v₀) :
    ∃ f : Model d → ℂ, AnalyticAt ℂ f x ∧ f x = 0 ∧
      (∀ v, fderiv ℂ f x v = 0 ↔ liftable F hs y v) ∧
      ∀ᶠ w in 𝓝 x, Smooth (pullback.snd p (s w)) → f w ≠ 0 := by
  let _ := F.prestable.proper
  let _ := F.prestable.flat
  let _ := F.prestable.lfp
  obtain ⟨Z,j,z,hz,hj,h⟩ :=
    actualRelativeStandardNodeChart_cover_openRelativeOne_arbitraryBase (p)
      (fun K _ b => (F.prestable.geometricFibres K b).nodal) (y o)
  obtain ⟨m,hm,_⟩ := actualEtale_lift_algebraicallyClosedPoint j y z hz
  rcases h with ⟨_,hd⟩ | hC
  · let _ : Smooth (j ≫ p) := SmoothOfRelativeDimension.smooth 1 _
    obtain ⟨w,hw,hw'⟩ := Jet.lift (j ≫ p) (Jet.point hs v₀) m
      (by rw [Jet.point_red,← Category.assoc,hm,he])
    exact (hn ⟨w ≫ j,by rw [← Category.assoc,hw,hm],by rw [Category.assoc,hw']⟩).elim
  obtain ⟨C⟩ := hC
  subst y
  exact function_of_chart F C hs m he v₀ hn

theorem choose_node {Y : Scheme.{0}} (q : Y ⟶ k) [LocallyOfFinitePresentation q]
    (hq : AtWorstNodal q) (x : Y) (hx : x ∉ q.smoothLocus) :
    ∃ z : k ⟶ Y, z ≫ q = 𝟙 _ ∧ z o = x ∧ ¬ SmoothAt q (z o) := by
  let h := actualNodalCurve_nonSmooth_point_closed q hq x hx
  refine ⟨pointOfClosedPoint q x h,pointOfClosedPoint_comp q x h,
    pointOfClosedPoint_apply q x h _,?_⟩
  rw [pointOfClosedPoint_apply]
  rintro ⟨P,j,hj,w,hw,hs⟩
  let _ : Smooth (j ≫ q) := SmoothOfRelativeDimension.smooth 1 _
  apply hx
  rw [← hw]
  change w ∈ j ⁻¹ᵁ q.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
  trivial

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
