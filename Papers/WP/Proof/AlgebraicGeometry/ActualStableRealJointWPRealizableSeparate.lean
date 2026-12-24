import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableSpread

/-! Limits at a smooth point and a node cannot coexist on a convergent marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0


variable (i : Index (families h))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₀" y:max => Pieces.curve (domains h) i (c₀ y)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "v₀" y:max => LocalChart.point (FramedChart.coordinates (domains h i)) (c₀ y)
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Metric Brody WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "marks" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "O" => IsLocalRing.closedPoint ℂ
local notation "SL₂" => SL(2, ℝ)

attribute [local instance] finiteType PointedPrestableFamily.lfp PointedPrestableFamily.proper
local notation "κ₀" => StableMarkedFamilyOver.ground (Pieces.family (domains h) i)
local notation "p₀" => (pr) ≫ (κ₀)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (domains h i))

variable {I : Type} (l : Ultrafilter I) (u : I → RealModel (WP.dimension g n))
    {x : RealModel (WP.dimension g n)}
    (hx : complexify (WP.dimension g n) x ∈ (domains h i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)

variable (r : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (u j))).prestable.projection]
    (he : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (u j))) (r j))
local notation "F" j:max => (plane h i (he j))

local notation "H" j:max => (whole h i (he j))
local notation "F₂" => (fun t : I × ℍ => plane h i (he (Prod.fst t)) (Prod.snd t))
local notation "disk" a:max j:max => (fun w : ℂ => plane h i (he j) (recenter (a j) w))

theorem cell_value (a : I → Point X₀) {p : Point X₀} (ha : Converges a L p)
    (ha' : ∀ᶠ j in L, a j ≫ pr = v₀(u j) ∧ ∀ t, a j ≠ v₀(u j) ≫ marks t) :
    ∃ z : I → ℍ, (∀ᶠ j in L, z j ∈ dirichletCell (Δ(r j)) UpperHalfPlane.I) ∧
      Converges (fun j => plane h i (he j) (z j)) L p := by
  classical
  let Q (j : I) (t : ℍ) :=
    t ∈ dirichletCell (Δ(r j)) UpperHalfPlane.I ∧ plane h i (he j) t = a j
  let z (j : I) := Classical.epsilon (Q j)
  have hz : ∀ᶠ j in L, Q j (z j) :=
    ha'.mono fun j hj => Classical.epsilon_spec (plane_surj h i (he j) _ (a j) hj.1 hj.2)
  obtain ⟨W,hW,k,w,v,hw,hv,hw'⟩ := ha
  refine ⟨z,hz.mono fun _ hj => hj.1,W,hW,k,w,v,hw,hv,?_⟩
  exact (hw'.and hz).mono fun _ hj => hj.1.trans hj.2.2.symm

include hx hu he in
theorem separated_points {r₀ : Raw} (hr : Tendsto r L (𝓝 r₀))
    (a b : I → Point X₀) (p q : Point X₀)
    (ha : Converges a L p) (hb : Converges b L q)
    (hp : p O ∉ (pr).smoothLocus) (hq : q O ∈ (pr).smoothLocus)
    (ho : ∀ t, q ≠ v₀ x ≫ marks t)
    (ht : ∀ᶠ j in L, a j ≫ pr = v₀(u j) ∧ b j ≫ pr = v₀(u j) ∧
      (∀ t, a j ≠ v₀(u j) ≫ marks t) ∧ ∀ t, b j ≠ v₀(u j) ≫ marks t) : False := by
  obtain ⟨z,hz,hz'⟩ := cell_value h i l u r he a ha (ht.mono fun _ hj => ⟨hj.1,hj.2.2.1⟩)
  obtain ⟨w,hw,hw'⟩ := cell_value h i l u r he b hb (ht.mono fun _ hj => ⟨hj.2.1,hj.2.2.2⟩)
  have h₁ : ∃ t, Tendsto z L (𝓝 t) := by
    by_contra hn
    obtain ⟨c,hc,hc'⟩ := escape l hr _ z hz hn
    exact not_short_node h i l u hx hu r he z p hp hz' c hc hc'
  have h₂ : ∃ t, Tendsto w L (𝓝 t) := by
    by_contra hn
    obtain ⟨c,hc,hc'⟩ := escape l hr _ w hw hn
    exact not_short h i l u hx hu r he w q hq ho hw' c hc hc'
  obtain ⟨s,hs⟩ := h₁
  obtain ⟨t,ht'⟩ := h₂
  have hk : IsClopen (locus h i l u r he p) :=
    ⟨closed_locus h i l u hx hu r he p,open_locus h i l u hx hu r he p hp⟩
  have hk' := hk.eq_univ ⟨s,stationary h i l u hx hu r he hs hz'⟩
  have hm : Converges (fun j => plane h i (he j) t) L p := by
    change t ∈ locus h i l u r he p
    rw [hk']
    trivial
  have he' := hm.unique pr (stationary h i l u hx hu r he ht' hw')
  exact hp (he' ▸ hq)

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
