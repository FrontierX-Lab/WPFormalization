import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberClosedLiftRetwist

/-! Read one angular model in the exact originally prescribed lifted
frames; the projected affine law survives both native basepoint choices. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.BoundaryRelabelProposal

variable (Δ Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ e ∈ F, c ≠ e → Disjoint (Classes.trace Δ c) (Classes.trace Δ e))
  (F' : Finset (Classes.Primitive Λ)) (z' : ℍ) (hz' : z' ∈ cutOpen Λ F')
  (hs' : ∀ c ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
    (Ico 0 (Classes.length Λ c)))
  (hd' : ∀ c ∈ F', ∀ e ∈ F', c ≠ e → Disjoint (Classes.trace Λ c) (Classes.trace Λ e))
  (i : BoundaryCutLift Δ F z) (j : BoundaryCutLift Λ F' z')

local notation "D" => pieceGroup Δ F z
local notation "D'" => pieceGroup Λ F' z'
local notation "k" => boundaryCutLiftComponent Δ F z i
local notation "k'" => boundaryCutLiftComponent Λ F' z' j
local notation "u₀" => fun t : ℝ => (namedPantsPhysicalAxis Δ F z i t).val
local notation "v₀" => fun t : ℝ => (namedPantsPhysicalAxis Λ F' z' j t).val
local notation "u₁" => fun t : ℝ => (retainedPantsPhysicalAxis Δ F z hz hs hd k t).val
local notation "v₁" => fun t : ℝ => (retainedPantsPhysicalAxis Λ F' z' hz' hs' hd' k' t).val
local notation "π'" => OrbitSurface.projection D'

/-- The actual signed periodic map on quotient circles is affine in
the prescribed real lift parameters after projection from the exact
based whole-plane comparison. -/
theorem native_named_moving_angular_projection
    (G : ℍ ≃ₜ ℍ) (E : D ≃* D') (hE : ∀ (a : D) x, G (a • x) = E a • G x)
    (u v : ℝ → ℍ) (hu : Isometry u) (hv : Isometry v)
    (hU : range u = range u₀) (hV : range v = range v₀)
    (a b : ℝ) (ha : a ≠ 0)
    (hModel : ∀ t, π' (G (u₁ t)) = π' (v₁ (a * t + b))) :
    ∃ p q : ℝ, p ≠ 0 ∧ ∀ t, π' (G (u t)) = π' (v (p * t + q)) := by
  have hu₀ : Isometry u₀ := namedPantsPhysicalAxis_isometry Δ F z i
  have hv₀ : Isometry v₀ := namedPantsPhysicalAxis_isometry Λ F' z' j
  obtain ⟨d,e,he,hD⟩ := coincident_axes_signed_parameters u u₀ hu hu₀ hU
  obtain ⟨d',e',he',hD'⟩ := coincident_axes_signed_parameters v₀ v hv₀ hv hV.symm
  obtain ⟨s,hS⟩ := named_pants_axis_eq_deck_canonical Δ F z hz hs hd i
  obtain ⟨s',hS'⟩ := named_pants_axis_eq_deck_canonical Λ F' z' hz' hs' hd' j
  have hFirst (t : ℝ) : π' (G (u₀ t)) = π' (G (u₁ t)) := by
    have he : u₀ t = s • u₁ t := (hS t).symm
    rw [he,hE,OrbitSurface.projection_smul]
  have hSecond (t : ℝ) : π' (v₁ t) = π' (v₀ t) := by
    have he : v₀ t = s' • v₁ t := (hS' t).symm
    rw [he,OrbitSurface.projection_smul]
  have hOne (d : ℝ) (h : d = 1 ∨ d = -1) : d ≠ 0 := by
    rcases h with h | h <;> simp [h]
  have hSlope : e' * a * e ≠ 0 := mul_ne_zero (mul_ne_zero (hOne e' he') ha) (hOne e he)
  refine ⟨e' * a * e,d' + e' * (a * d + b),hSlope,?_⟩
  intro t
  calc
    π' (G (u t)) = π' (G (u₀ (d + e * t))) := congrArg (π' ∘ G) (hD t)
    _ = π' (G (u₁ (d + e * t))) := hFirst _
    _ = π' (v₁ (a * (d + e * t) + b)) := hModel _
    _ = π' (v₀ (a * (d + e * t) + b)) := hSecond _
    _ = π' (v (d' + e' * (a * (d + e * t) + b))) := congrArg π' (hD' _)
    _ = π' (v ((e' * a * e) * t + (d' + e' * (a * d + b)))) := by
      apply congrArg (π' ∘ v)
      ring

end WP.V5.Local.MarkedReference
