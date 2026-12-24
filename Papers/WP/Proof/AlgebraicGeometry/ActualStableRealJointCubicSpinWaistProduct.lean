import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistPeriod

/-! Keep the two labelled peripheral factors in the actual normalized waist period. -/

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

open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking

theorem waist_product_primitive (hx : x ∈ K.strip i) :
    ∃ (d : W) (A : SL₂),
      (∃ b : W, pslConjugateOrInverse ((P₁).generator t.succ) b ∧ d = b * (P₁).generator 0) ∧
      NormalizesImageAxis (flow.f x).val d A ∧
      (∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d) ∧
      K.moment i =ᶠ[𝓝 x] (fun y => physicalLength ((flow.f y).val.hom d) ^ 2 / 2) := by
  have h := K.strip_active i hx
  have he := K.flow_moment flow
  rw [he.self_of_nhds] at h
  obtain ⟨D, F, j, hpair, _, hm⟩ := active_model hr₁ K.stable
    (Fin.succ_ne_zero t).symm (toMarkedClass (flow.f x)) h
  obtain ⟨q, _, hq⟩ := (flow.regular _).frame (axial F (flow.f x) j)
  refine ⟨(D.axis j).deck, q x, hpair, hq.self_of_nhds, (D.axis j).primitive, ?_⟩
  have hc : ContinuousAt (fun y => toMarkedClass (flow.f y)) x :=
    continuous_quot_mk.continuousAt.comp flow.regular.continuous
  filter_upwards [he, hc.eventually hm] with y ha hb
  rw [ha]
  exact hb.2.2.1.trans (by rw [← chart_length F, F.actualLength])

theorem waist_product_period (hc : MarkedFlow.Control hr₁ i flow) (hx : x ∈ K.strip i) :
    ∃ (d : W) (A T : SL₂),
      let L := physicalLength ((flow.f x).val.hom d)
      (∃ a b : W, pslConjugateOrInverse ((P₁).generator 0) a ∧
        pslConjugateOrInverse ((P₁).generator t.succ) b ∧ d = b * a) ∧
      NormalizesImageAxis (flow.f x).val d A ∧ (∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d) ∧
      0 < L ∧ L < 1 / 4 ∧ K.moment i x = L ^ 2 / 2 ∧
      (∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u) ∧
      (∀ u : ℍ, diskRead T (Axial.diagonal L • u) = flow.deck d (diskRead T u)) ∧
      ∀ v, fderiv ℝ (K.moment i) x v =
        L * (∫ r in (0 : ℝ)..L, 2 * (flow.waistLogQ T v r).re) := by
  obtain ⟨d,A,⟨b,hb,heq⟩,ha,hp,he⟩ := K.waist_product_primitive flow hx
  obtain ⟨T,ht,hd⟩ := flow.waist_matrix d A ha
  let L := physicalLength ((flow.f x).val.hom d)
  have hL : 0 < L := ha.1
  have hM : K.moment i x = L ^ 2 / 2 := he.self_of_nhds
  have hS : L < 1 / 4 := by
    have h₀ : turnRadius ≤ 1 / 2 := min_le_left _ _
    nlinarith [hx.2, K.small, turnRadius_pos]
  have h₀ : pslConjugateOrInverse ((P₁).generator 0) ((P₁).generator 0) :=
    ⟨1,Or.inl (by simp)⟩
  exact ⟨d,A,T,⟨(P₁).generator 0,b,h₀,hb,heq⟩,ha,hp,hL,hS,hM,ht,hd,
    K.waist_moment_read flow hc ha he ht hd⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
