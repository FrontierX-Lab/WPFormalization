import Papers.WP.Proof.Local.GenuineCutModuli.ActualCuffLiftedPhase
import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PrimitiveParameters

/-! A signed original arclength match fixes the actual oriented deck
conjugacy class of the primitive seam. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.RootedGeodesics

variable (Δ Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (c : Classes.Primitive Δ) (d : Classes.Primitive Λ) (flip : Bool)

local notation "A" => Classes.representative Δ c
local notation "B" => Classes.representative Λ d
local notation "p" => (deckEquiv Δ).symm (A).deck
local notation "q" => (deckEquiv Λ).symm (B).deck

omit [DiscreteTopology Δ] in
/-- Even after lifting only one point initially, the actual oriented
primitive seam word is transported with exactly its indicated reversal. -/
theorem original_oriented_seam_deck_readout
    (G : ℍ ≃ₜ ℍ) (M : Δ ≃* Λ) (hDeck : ∀ (a : Δ) z, G (a • z) = M a • G z)
    (hProjection : ∀ t : ℝ, OrbitSurface.projection Λ (G ((A).axis t)) =
      OrbitSurface.projection Λ ((B).axis
        (((if flip then -1 else (1 : ℤ)) • t) * ((Classes.length Δ c)⁻¹ * Classes.length Λ d)))) :
    ∃ a : Λ, M p = a * (if flip then q⁻¹ else q) * a⁻¹ := by
  let u := (A).axis
  let v := (B).axis
  let L := Classes.length Δ c
  let L' := Classes.length Λ d
  let k : ℤ := if flip then -1 else 1
  let R (t : ℝ) : ℝ := (k • t) * (L⁻¹ * L')
  let q' : Λ := if flip then q⁻¹ else q
  have hu : Continuous u := (A).isometry.continuous
  have hv : Continuous v := (B).isometry.continuous
  have hR : Continuous R := by
    change Continuous (fun t : ℝ => (k • t) * (L⁻¹ * L'))
    simp only [zsmul_eq_mul]
    fun_prop
  have hL : 0 < L := Classes.length_pos Δ c
  obtain ⟨a,ha⟩ := original_real_curve_lift_from_pointwise_projection Λ
    (fun t => G (u t)) (fun t => v (R t)) (G.continuous.comp hu) (hv.comp hR) hProjection
  have hOrigin : R 0 = 0 := by simp [R]
  have hP : R L = if flip then -L' else L' := by
    cases flip <;> simp [R,k,← mul_assoc,hL.ne']
  have hA₁ : (p : Δ) • u 0 = u L := by
    have h := primitive_axis_translate Δ A 0
    rw [zero_add] at h
    exact h
  have hB₁ : q' • v 0 = v (R L) := by
    rw [hP]
    cases flip
    · have h := primitive_axis_translate Λ B 0
      rw [zero_add] at h
      exact h
    · apply (MulAction.injective (q : Λ))
      change q • (q⁻¹ • v 0) = q • v (-L')
      rw [smul_inv_smul]
      have h := primitive_axis_translate Λ B (-L')
      rw [show -L' + (B).period = 0 from neg_add_cancel L'] at h
      exact h.symm
  have hA₀ : G (u 0) = a • v 0 := by
    have h := ha 0
    rw [hOrigin] at h
    exact h
  have hA₁' : G (u L) = a • (q' • v 0) := by
    exact (ha L).trans (congrArg (fun z : ℍ => a • z) hB₁.symm)
  have hWords : (M p * a) • v 0 = (a * q') • v 0 := by
    rw [mul_smul,mul_smul,← hA₀,← hDeck, hA₁,hA₁']
  have hMul := IsCancelSMul.right_cancel (M p * a) (a * q') (v 0) hWords
  exact ⟨a, by rw [← hMul,mul_inv_cancel_right]⟩

end WP.V5.Local.MarkedReference
