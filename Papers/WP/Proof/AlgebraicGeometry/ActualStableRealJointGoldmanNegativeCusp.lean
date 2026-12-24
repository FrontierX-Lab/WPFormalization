import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanNegativePrimitive

/-! The primitive label on a reflected native cusp cylinder is the inverse label. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods.Filling
open Developing.Mirror
open WP.V5.Local.FN
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation (horizontal)

variable (Ω Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Ω] [IsCancelSMul Ω ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

theorem original_cusp_negative_primitive_conjugacy
    (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 4) (c : ParabolicCuspClass Ω)
    (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 4) (d : ParabolicCuspClass Λ)
    (H : OrbitSurface Ω ≃ₜ OrbitSurface Λ) (G : ℍ ≃ₜ ℍ) (M : Ω ≃* Λ)
    (hIso : IsotopicToIdentity (G.trans vertical))
    (hG : ∀ x, OrbitSurface.projection Λ (G x) = H (OrbitSurface.projection Ω x))
    (hM : ∀ (δ : Ω) x, G (δ • x) = M δ • G x)
    (R : ℝ) (hR₀ : 0 ≤ R)
    (hR : let S := actualClosedCuspCylinders Ω a ha ha';
      let T := actualClosedCuspCylinders Λ b hb hb'
      ∀ p : S.ends c, R ≤ (S.chart c p).1.val →
        ∃ q : T.ends d, q.val = H p.val ∧ (T.chart d q).1 = (S.chart c p).1) :
    ∃ δ : Λ, M (positiveCuspPrimitive Ω c) = δ * (positiveCuspPrimitive Λ d)⁻¹ * δ⁻¹ := by
  obtain ⟨δ,h⟩ := original_cusp_primitive_deck_reversal Ω Λ a ha ha' c b hb hb' d
    H G M hIso hG hM R hR₀ hR
  refine ⟨δ,?_⟩
  change M.toMonoidHom (positiveParabolicGenerator (cuspClassPrimitive Ω c).val (cuspClassShift Ω
    c)) =
    δ * (positiveParabolicGenerator (cuspClassPrimitive Λ d).val (cuspClassShift Λ d))⁻¹ * δ⁻¹
  rw [map_positiveParabolicGenerator]
  have he : (positiveParabolicGenerator (cuspClassPrimitive Λ d).val (cuspClassShift Λ d))⁻¹ =
      positiveParabolicGenerator (cuspClassPrimitive Λ d).val⁻¹ (cuspClassShift Λ d) := by
    simp only [positiveParabolicGenerator, apply_ite Inv.inv]
  rw [he]
  apply positive_parabolic_generator_conj_of_sign
  rcases h with h | h
  · exact Or.inr (by rw [inv_inv]; exact h)
  exact Or.inl h

end WP.V5.Local.MarkedReference
