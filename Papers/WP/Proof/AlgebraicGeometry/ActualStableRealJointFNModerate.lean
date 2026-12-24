import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHeightBound

/-! Only the two Hermitian form estimates remain in the analytic crossing chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

namespace Poincare

variable {d : ℕ}

open ComplexEtale.Crossing

theorem Coordinates.patch {U : Set (RealModel d)} {p : RealModel d}
    (C : Coordinates U p) {Q : RealModel d → Prop} (h : ∀ᶠ x in 𝓝 p, x ∈ U → Q x) :
    ∃ S : Set (RealModel d), IsOpen S ∧ p ∈ S ∧ ∃ (P : Patch (S ∩ U)) (B : ℝ),
      0 ≤ B ∧ ∀ x ∈ S ∩ U, ‖(P.deriv x).symm.toContinuousLinearMap‖ ≤ B ∧
        P.frame x = C.frame x ∧ Q x := by
  obtain ⟨T,L,B,hT,hp,hi,hB,hd⟩ := Smoothing.controlled_chart
    (C.smooth.of_le (show (1 : ℕ∞ω) ≤ ω by simp)) C.derivative
  obtain ⟨S,hS,ho,hp'⟩ := mem_nhds_iff.mp ((hT.eventually_mem hp).and (C.maps.and h))
  let P : Patch (S ∩ U) := {
    punctured := mask C.axes
    coord := C.coord
    chart := fun _ hx => (hS hx.1).2.1 hx.2
    inj := hi.mono fun _ hx => (hS hx.1).1
    deriv := L
    differentiable := fun _ hx => (hd _ (hS hx.1).1).1 }
  refine ⟨S,ho,hp',P,B,hB,fun x hx =>
    ⟨(hd x (hS hx.1).1).2,?_,(hS hx.1).2.2 hx.2⟩⟩
  rw [Coordinates.frame,(hd x (hS hx.1).1).1.fderiv,ContinuousLinearMap.inverse_equiv]
  rfl

end Poincare

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

namespace SmoothCurves.Metrics

variable {hr} (M : Metrics hr) (L : Fin n → ℝ)

/-- The local metric estimates only involve the curvature and the connection difference. -/
def Moderate (i : Idx) (p : V) : Prop :=
  ∀ C : Poincare.Coordinates (smoothOpen hr i) p,
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i →
      ‖(M.curvature L i x).compContinuousLinearMap (C.frame x)‖ ≤ B ∧
      ‖((M.connections.potential L).form i x).compContinuousLinearMap (C.frame x)‖ ≤ B

theorem log_of_moderate (T : Poincare.Test hr) (h : Poincare.Test.Positive hr T)
    (i : Idx) (p : V) (hp : p ∈ (charts hr).C.chart i)
    (hT : Poincare.Dominates (smoothOpen hr i) p (T.value i))
    (hm : M.Moderate L i p) : M.LogBounds L (Poincare.Test.height hr T h) i p := by
  obtain ⟨C,B,_,hc⟩ := Poincare.dominated_height hr T h i p hp hT
  obtain ⟨A,_,ha⟩ := hm C
  obtain ⟨S,ho,hp',P,D,hD,hd⟩ := C.patch ((hc.and ha).mono
    fun _ hx hu => And.intro (hx.1 hu) (hx.2 hu))
  refine ⟨S,ho,hp',P,max D (max A B),hD.trans (le_max_left _ _),fun x hx => ?_⟩
  obtain ⟨h₁,he,h₂,h₃,h₄⟩ := hd x hx
  have hA' : A ≤ max D (max A B) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB' : B ≤ max D (max A B) := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [he]
  exact ⟨h₁.trans (le_max_left _ _),h₃.trans hA',h₂.trans hB',h₄.trans hA'⟩

end SmoothCurves.Metrics
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
