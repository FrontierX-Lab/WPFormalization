import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistMiddle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistStrip

/-! The moment differential as the real period of the actual quadratic differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

open Physical OpenSmoothChartArrows MeasureTheory WP.External
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "V" => RealModel d₀
open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

open _root_.AlgebraicGeometry Physical.Holonomy Physical.Holonomy.Goldman
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open scoped MatrixGroups Matrix.Norms.Elementwise
local notation "W" => Deck (Subtype.val (actualWPReference g (n + 1) hr₁))
local notation "SL₂" => SL(2, ℝ)

variable {i : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}
    [Smooth ((domains (stable_succ hr)).curve i
      (complexify (WP.dimension g (n + 1)) x)).prestable.projection]
    (flow : Surface.Path.MarkedFlow (stable_succ hr) i x)

open scoped UpperHalfPlane
open Surface.Path Physical.Holonomy.Goldman.Periods.Filling.Developing

theorem waist_moment_read (hc : MarkedFlow.Control hr₁ i flow)
    {d : W} {A T : SL(2, ℝ)} (ha : NormalizesImageAxis (flow.f x).val d A)
    (he : K.moment i =ᶠ[𝓝 x] (fun y => physicalLength ((flow.f y).val.hom d) ^ 2 / 2))
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hd : ∀ u : ℍ, diskRead T (Axial.diagonal (physicalLength ((flow.f x).val.hom d)) • u) =
      flow.deck d (diskRead T u)) (v : V) :
    let L := physicalLength ((flow.f x).val.hom d)
    fderiv ℝ (K.moment i) x v =
      L * (∫ r in (0 : ℝ)..L, 2 * (flow.waistLogQ T v r).re) := by
  intro L
  let z := UpperHalfPlane.I
  have hz : waistLine T z L = flow.deck d (waistLine T z 0) := by
    have h₀ : Axial.diagonal 0 • z = z := by
      apply UpperHalfPlane.ext
      rw [Axial.diagonal_smul, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
      simp
    rw [waistLine,waistLine,h₀]
    exact hd z
  have hl := ((flow.regular d).length
    (axial_of_frame _ A ha.1 ha.2)).differentiableAt one_ne_zero
  have hh (r : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 / 2) r r := by
    convert ((hasDerivAt_id' r).pow 2).div_const 2 using 1
    norm_num
  have hd' := ((hh _).comp_hasFDerivAt x hl.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd'
  simp_rw [← flow.waist_speed_quadratic hc ht v,MarkedFlow.waistSpeed]
  rw [flow.length_period hc v d A ha (waist_line_smooth T z) (fun _ => diskRead_mem _ _) hz,
    he.fderiv_eq,hd']
  rfl

theorem waist_quadratic_period (hc : MarkedFlow.Control hr₁ i flow) (hx : x ∈ K.strip i) :
    ∃ (d : W) (A T : SL₂),
      let L := physicalLength ((flow.f x).val.hom d)
      NormalizesImageAxis (flow.f x).val d A ∧ (∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d) ∧
      0 < L ∧ L < 1 / 4 ∧ K.moment i x = L ^ 2 / 2 ∧
      (∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u) ∧
      (∀ u : ℍ, diskRead T (Axial.diagonal L • u) = flow.deck d (diskRead T u)) ∧
      ∀ v, fderiv ℝ (K.moment i) x v =
        L * (∫ r in (0 : ℝ)..L, 2 * (flow.waistLogQ T v r).re) := by
  obtain ⟨d,A,ha,hp,he⟩ := K.waist_primitive flow hx
  obtain ⟨T,ht,hd⟩ := flow.waist_matrix d A ha
  let L := physicalLength ((flow.f x).val.hom d)
  have hL : 0 < L := ha.1
  have hM : K.moment i x = L ^ 2 / 2 := he.self_of_nhds
  have hS : L < 1 / 4 := by
    have h₀ : turnRadius ≤ 1 / 2 := min_le_left _ _
    nlinarith [hx.2, K.small, turnRadius_pos]
  exact ⟨d,A,T,ha,hp,hL,hS,hM,ht,hd,K.waist_moment_read flow hc ha he ht hd⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
