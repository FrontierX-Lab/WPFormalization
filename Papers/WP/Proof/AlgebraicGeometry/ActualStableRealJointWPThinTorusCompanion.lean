import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferOrdered
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSecondVector
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutJointFN

/-! Distinct active pairs supply genuine transverse secondary cuffs. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


open Physical Physical.Surgery
namespace Torus
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

local notation "L₀" => I₀ → ℝ

local notation "d₀" => WP.dimension g n
open Boundary


variable {x : RealModel (WP.dimension g n)}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {s : RealModel (WP.dimension g n) → BorderedWP.Moduli (actualWPPeripheral g n h) 0}
    {D : ReferencePants (actualWPReference g n h) (actualWPPeripheral g n h) g}
    {k : Fin (WP.dimension g n)}

theorem companion (hs : 2 < 2 * g + (n - 2)) {u v : Fin n}
    (hk : BasedWaist D k p q) (hp : p ≠ q) (hu : u ≠ v)
    (h₀ : p ≠ u) (h₁ : p ≠ v) :
    Outside.project (D.axis k).deck ∈ Outside.curves (P₀) u v := by
  refine ⟨(D.axis k).deck,⟨_,(D.axis k).isometry,_,(D.axis k).period_pos,
    (D.axis k).translates⟩,(D.axis k).primitive,?_,rfl⟩
  obtain ⟨b,hb,hk'⟩ := hk
  intro c d hc hd
  have hn : 2 ≤ n := by
    by_contra! hn
    exact hp (Fin.ext (by omega))
  obtain ⟨r,hr⟩ : ∃ r, n = r + 2 := ⟨n-2,by omega⟩
  subst n
  rw [hk']
  exact pair_separate (show 2 < 2 * g + r by omega) p q u v hp h₀ h₁ hu _ _ _ _
    (pslConjugateOrInverse_equivalence.refl _) hb hc hd

theorem moment_lift (hs : 2 < 2 * g + (n - 2))
    (F : ClassicalFNCoordinates D 0) (hk : BasedWaist D k p q)
    (hl : cuff D k (m x) < turnRadius) (hc : ContDiffAt ℝ 1 (coords F ∘ m) x)
    (he : ∀ᶠ y in 𝓝 x, s y = forgetMarking (P₀) 0 (m y)) (v : V) :
    fderiv ℝ (pairMoment p q ∘ s) x v =
      cuff D k (m x) * fderiv ℝ (cuff D k ∘ m) x v := by
  have hu : pairMoment p q ∘ s =ᶠ[𝓝 x]
      (fun z => pairMoment p q (forgetMarking (P₀) 0 (m z))) :=
    he.mono fun _ e => congrArg (pairMoment p q) e
  rw [hu.fderiv_eq,(moment_site h hs hk F hl hc).fderiv_eq,
    fderiv_comp x (moment_deriv k _).differentiableAt (hc.differentiableAt one_ne_zero),
    (moment_deriv k _).fderiv,ContinuousLinearMap.comp_apply,smul_apply,
    cuff_derivative F m k (hc.differentiableAt one_ne_zero),split_length]
  change coords F (m x) (ordered d₀ (.inl k)) * _ = _
  rw [show coords F (m x) (ordered d₀ (.inl k)) = cuff D k (m x) from coords_cuff F k _]
  rfl

end Torus

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
