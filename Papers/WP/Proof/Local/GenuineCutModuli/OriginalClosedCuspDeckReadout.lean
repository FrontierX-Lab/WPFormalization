import Papers.WP.Proof.Local.MarkedReference.ActualEndDeckTransport

/-! A genuine deep original cusp match reads the target primitive class
from the ambient equivariant lift even when the source tail is seen in a
cut stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive (mapLoop)

variable (Ω Δ Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Ω] [IsCancelSMul Ω ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (a : ℝ) (ha : 0 < a) (ha' : a < 1/4) (c : ParabolicCuspClass Ω)
  (b : ℝ) (hb : 0 < b) (hb' : b < 1/4) (d : ParabolicCuspClass Λ)

local notation "S" => actualClosedCuspCylinders Ω a ha ha'
local notation "γ" => (cuspClassPrimitive Ω c).val
local notation "δ" => (cuspClassPrimitive Λ d).val

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
include hb hb' in
/-- A sufficiently deep entire source tail carries the original primitive
cusp deck class, allowing the two choices of primitive orientation. -/
theorem original_closed_cusp_deck_readout
    (j : Ω →* Δ) (Q : OrbitSurface Ω → OrbitSurface Δ)
    (hAct : ∀ x : ℍ, (j γ) • x = γ • x)
    (hQ : ∀ x, Q (OrbitSurface.projection Ω x) = OrbitSurface.projection Δ x)
    (hNe : j γ ≠ 1) (hPrim : ∀ (v : Δ) (m : ℕ), 2 ≤ m → v ^ m ≠ j γ)
    (H : OrbitSurface Δ ≃ₜ OrbitSurface Λ) (G : ℍ ≃ₜ ℍ) (M : Δ ≃* Λ)
    (hProj : ∀ x, OrbitSurface.projection Λ (G x) = H (OrbitSurface.projection Δ x))
    (hDeck : ∀ (u : Δ) x, G (u • x) = M u • G x)
    (R : ℝ) (hTail : ∀ p : (S).ends c, R ≤ (((S).chart c) p).1.val →
      H (Q p.val) ∈ closure (cuspClassRegionAt Λ b d)) :
    ∃ u : Λ, M (j γ) = u * δ * u⁻¹ ∨ M (j γ) = u * δ⁻¹ * u⁻¹ := by
  obtain ⟨f,U,hU,hUE,hAbove⟩ := actual_cusp_horocycle_above Ω a ha ha' c R
  let F : C(unitInterval,ℍ) := (⟨G,G.continuous⟩ : C(ℍ,ℍ)).comp U
  have hProjection (t : unitInterval) : OrbitSurface.projection Λ (F t) = H (Q (f.map t)) := by
    change OrbitSurface.projection Λ (G (U t)) = _
    rw [hProj, ← hQ, show OrbitSurface.projection Ω (U t) = f.map t from congrFun hU t]
  let g : ClosedLoop (OrbitSurface Λ) := {
    map := ⟨fun t => OrbitSurface.projection Λ (F t),
      (OrbitSurface.continuous_projection Λ).comp F.continuous⟩
    closed := (hProjection 0).trans ((congrArg (H ∘ Q) f.closed).trans (hProjection 1).symm) }
  have hEnd : F 1 = (M (j γ) : SL(2, ℝ)) • F 0 := by
    change G (U 1) = M (j γ) • G (U 0)
    rw [hUE,show (γ : SL(2, ℝ)) • U 0 = j γ • U 0 from (hAct _).symm,hDeck]
  obtain ⟨L,hL⟩ := actual_closed_cusp_factors_cyclic Λ b hb hb' d
  have hIn (t : unitInterval) : g.map t ∈ closure (cuspClassRegionAt Λ b d) := by
    obtain ⟨p,hp,hr⟩ := hAbove t
    change OrbitSurface.projection Λ (F t) ∈ closure (cuspClassRegionAt Λ b d)
    rw [hProjection t,← hp]
    exact hTail p hr
  let v : ClosedLoop (closure (cuspClassRegionAt Λ b d)) := {
    map := ⟨fun t => ⟨g.map t,hIn t⟩,g.map.continuous.subtype_mk hIn⟩
    closed := Subtype.ext g.closed }
  have hNe' : M (j γ) ≠ 1 := fun h => hNe (M.injective (h.trans M.map_one.symm))
  have hPrim' (w : Λ) (m : ℕ) (hm : 2 ≤ m) : w ^ m ≠ M (j γ) := by
    intro he
    apply hPrim (M.symm w) m hm
    rw [← map_pow,he,M.symm_apply_apply]
  exact primitive_cyclic_quotient_loop_deck_conjugacy Λ δ (M (j γ)) hNe' hPrim'
    g F rfl hEnd (mapLoop L v) (fun t => hL ⟨g.map t,hIn t⟩)

end WP.V5.Local.MarkedReference
