import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorArea
import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingLift

/-! The whole original covering lift and a genuine chamber lift give
conjugate deck identifications on that chamber's actual stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable (Δ Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (Λ₀ : Subgroup SL(2, ℝ)) (hΛ₀ : Λ₀ ≤ Λ)

local notation "Ω" => pieceGroup Δ F z
local notation "U" => cutComponent Δ F z
local notation "i" => Subgroup.inclusion (pieceGroup_le Δ F z)
local notation "j" => Subgroup.inclusion hΛ₀

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
include hz in
/-- When the two lifts are the exact same quotient map on one genuine
connected open chamber, a single ambient deck translation relates every
word of its actual stabilizer. -/
theorem original_ambient_chamber_deck_conjugacy
    (G g : ℍ ≃ₜ ℍ) (M : Δ ≃* Λ) (m : Ω ≃* Λ₀)
    (hM : ∀ (δ : Δ) x, G (δ • x) = M δ • G x)
    (hm : ∀ (δ : Ω) x, g (δ • x) = m δ • g x)
    (hProjection : ∀ x ∈ U, OrbitSurface.projection Λ (G x) = OrbitSurface.projection Λ (g x)) :
    ∃ δ : Λ, ∀ a : Ω, M (i a) = δ * j (m a) * δ⁻¹ := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  have hzU : z ∈ U := mem_cutComponent Δ F z hz
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Λ (g z) (G z)).mp (hProjection z hzU).symm
  let f (x : U) : ℍ := δ • g x.val
  let f' (x : U) : ℍ := G x.val
  have hF (x : U) : OrbitSurface.projection Λ (f x) = OrbitSurface.projection Λ (f' x) :=
    (OrbitSurface.projection_smul Λ δ _).trans (hProjection x.val x.property).symm
  have hComp : OrbitSurface.projection Λ ∘ f = OrbitSurface.projection Λ ∘ f' := funext hF
  have hf : Continuous f := (continuous_const_smul ((δ : Λ) : SL(2, ℝ))).comp
    (g.continuous.comp continuous_subtype_val)
  have hf' : Continuous f' := G.continuous.comp continuous_subtype_val
  have hAgree := (OrbitSurface.projection_isCoveringMap Λ).eq_of_comp_eq hf hf' hComp ⟨z,hzU⟩ hδ
  refine ⟨δ,fun a => ?_⟩
  have hAz : a • z ∈ U := pieceComponent_invariant Δ F z a z hzU
  have hAt := congrFun hAgree ⟨a • z,hAz⟩
  have hZ := congrFun hAgree ⟨z,hzU⟩
  have hWords : (M (i a) * δ) • g z = (δ * j (m a)) • g z := by
    rw [mul_smul,mul_smul]
    change M (i a) • f ⟨z,hzU⟩ = δ • (m a • g z)
    rw [hZ]
    change M (i a) • G z = δ • (m a • g z)
    rw [← hM]
    change G (a • z) = δ • (m a • g z)
    exact hAt.symm.trans (congrArg (fun q : ℍ => δ • q) (hm a z))
  have he := IsCancelSMul.right_cancel _ _ (g z) hWords
  simpa only [mul_inv_cancel_right] using congrArg (fun u : Λ => u * δ⁻¹) he

end WP.V5.Local.MarkedReference
