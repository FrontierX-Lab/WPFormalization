import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistNative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeTrace

/-! Uniform bounds for the physical moment differential and the Hamiltonian turn. -/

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

open Surface.Path
local notation "Jv" v:max => SmoothCurves.rotation d₀ v
local notation "Q" => K.N.metrics.curvature 0 i x

theorem waist_wp_differential (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hx : x ∈ K.strip i) (v : V) :
    fderiv ℝ (K.moment i) x v ^ 2 ≤
      16384 * Real.sqrt (2 * K.moment i x) ^ 3 * Q ![v, Jv v] := by
  let _ := hx.1.2.2
  obtain ⟨flow,hc⟩ := controlled_flow hr₁ i x hx.1.2
  obtain ⟨S,he⟩ := K.native_curvature hK hN i flow.valid
  obtain ⟨d,_,T,_,_,hL,_,hm,_,hi,h⟩ := K.waist_mass_bound flow hc hx
  let L := physicalLength ((flow.f x).val.hom d)
  have hl : Real.sqrt (2 * K.moment i x) = L := by
    have hm' : 2 * K.moment i x = L ^ 2 := by rw [hm]; unfold L; ring
    rw [hm',Real.sqrt_sq hL.le]
  rw [hl,he,complex_rotation]
  exact (h v).2.trans (mul_le_mul_of_nonneg_left
    (flow.waist_area_le_native S hc v hi) (by positivity))

theorem waist_wp_of_pair (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hx : x ∈ K.strip i) {τ : V} (hQ : ∀ v, Q ![τ, v] = -fderiv ℝ (K.moment i) x v) :
    Q ![τ, Jv τ] ≤ 16384 * Real.sqrt (2 * K.moment i x) ^ 3 := by
  have he : Q ![Jv τ, Jv (Jv τ)] = Q ![τ, Jv τ] := by
    rw [K.N.curvature_apply i hx.1.2,K.N.curvature_apply i hx.1.2,K.N.levi_rotate i hx.1.2]
  have h := K.waist_wp_differential hK hN hx (Jv τ)
  rw [he,← neg_sq,← hQ] at h
  by_cases hp : 0 < Q ![τ, Jv τ]
  · rw [sq] at h
    exact (mul_le_mul_iff_left₀ hp).mp h
  exact (not_lt.mp hp).trans (by positivity)

theorem waist_wp_turn (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hx : x ∈ K.strip i) (hn : liouville Q ≠ 0) :
    ∃ τ : V, K.connection i x ![τ] = 1 ∧ (∀ v, K.bending i x ![τ, v] = 0) ∧
      (∀ v, Q ![τ, v] = -fderiv ℝ (K.moment i) x v) ∧
      Q ![τ, Jv τ] ≤ 16384 * Real.sqrt (2 * K.moment i x) ^ 3 := by
  obtain ⟨τ,hτ,hb,hQ⟩ := K.regular_turn i hx.1.2 hn (hx.2.trans (half_lt_self K.positive))
  exact ⟨τ,hτ,hb,hQ,K.waist_wp_of_pair hK hN hx hQ⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
