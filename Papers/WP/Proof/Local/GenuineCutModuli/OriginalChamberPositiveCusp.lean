import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCuspPrimitiveOrientation
import Papers.WP.Proof.Local.GenuineCutModuli.PositiveOriginalCuspGenerator
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspClasses

/-! Positive original cusp generators are preserved by the exact oriented
native chamber comparison and by inclusion into the original surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.V5.Local.FN
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

variable (Ω Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Ω] [IsCancelSMul Ω ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

/-- The literal oriented equivariant plane comparison descends to its
original complete quotient. -/
def originalSLOrbitHomeomorph (G : ℍ ≃ₜ ℍ) (M : Ω ≃* Λ)
    (hM : ∀ (δ : Ω) x, G (δ • x) = M δ • G x) : OrbitSurface Ω ≃ₜ OrbitSurface Λ := by
  apply Homeomorph.Quotient.congr G
  intro x y
  rw [← Quotient.eq,← Quotient.eq]
  change OrbitSurface.projection Ω x = OrbitSurface.projection Ω y ↔
    OrbitSurface.projection Λ (G x) = OrbitSurface.projection Λ (G y)
  simp only [OrbitSurface.projection_eq_iff]
  constructor
  · rintro ⟨δ,rfl⟩
    exact ⟨M δ,(hM δ x).symm⟩
  · rintro ⟨δ,hδ⟩
    obtain ⟨g,rfl⟩ := M.surjective δ
    exact ⟨g,G.injective ((hM g x).trans hδ)⟩

omit [DiscreteTopology Ω] [IsCancelSMul Ω ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ] in
theorem originalSLOrbitHomeomorph_projection (G : ℍ ≃ₜ ℍ) (M : Ω ≃* Λ)
    (hM : ∀ (δ : Ω) x, G (δ • x) = M δ • G x) (x : ℍ) :
    originalSLOrbitHomeomorph Ω Λ G M hM (OrbitSurface.projection Ω x) = OrbitSurface.projection Λ (G x) := rfl

/-- Equality of the actual deep radii fixes the positive sign of the
primitive original cusp word under the original oriented lift. -/
theorem original_cusp_positive_primitive_conjugacy
    (a : ℝ) (ha : 0 < a) (ha' : a < 1/4) (c : ParabolicCuspClass Ω)
    (b : ℝ) (hb : 0 < b) (hb' : b < 1/4) (d : ParabolicCuspClass Λ)
    (H : OrbitSurface Ω ≃ₜ OrbitSurface Λ) (G : ℍ ≃ₜ ℍ) (M : Ω ≃* Λ)
    (hIso : IsotopicToIdentity G)
    (hG : ∀ x, OrbitSurface.projection Λ (G x) = H (OrbitSurface.projection Ω x))
    (hM : ∀ (δ : Ω) x, G (δ • x) = M δ • G x)
    (R : ℝ) (hR₀ : 0 ≤ R)
    (hR : let S := actualClosedCuspCylinders Ω a ha ha'; let T := actualClosedCuspCylinders Λ b hb hb'
      ∀ p : S.ends c, R ≤ (S.chart c p).1.val →
        ∃ q : T.ends d, q.val = H p.val ∧ (T.chart d q).1 = (S.chart c p).1) :
    ∃ δ : Λ, M (positiveCuspPrimitive Ω c) = δ * positiveCuspPrimitive Λ d * δ⁻¹ := by
  obtain ⟨δ,h⟩ := original_cusp_primitive_deck_orientation Ω Λ a ha ha' c b hb hb' d
    H G M hIso hG hM R hR₀ hR
  refine ⟨δ,?_⟩
  change M.toMonoidHom (positiveParabolicGenerator (cuspClassPrimitive Ω c).val (cuspClassShift Ω c)) =
    δ * positiveParabolicGenerator (cuspClassPrimitive Λ d).val (cuspClassShift Λ d) * δ⁻¹
  rw [map_positiveParabolicGenerator]
  exact positive_parabolic_generator_conj_of_sign (M (cuspClassPrimitive Ω c).val)
    (cuspClassPrimitive Λ d).val δ (cuspClassShift Ω c) (cuspClassShift Λ d) h

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "D" => pieceGroup Δ F z
local notation "i" => Subgroup.inclusion (pieceGroup_le Δ F z)

/-- The actual original inclusion preserves the positive cusp conjugacy
class, with no choice of orientation on the initially supplied class. -/
theorem native_positive_cusp_ambient_conjugacy
    (c : ParabolicCuspClass D) :
    ∃ δ : Δ, i (positiveCuspPrimitive D c) =
      δ * positiveCuspPrimitive Δ (finiteCutCuspClassMap Δ F z hz c) * δ⁻¹ := by
  let d := finiteCutCuspClassMap Δ F z hz c
  let p := promotePieceParabolic Δ F z hz (cuspClassPrimitive D c)
  let q := cuspClassPrimitive Δ d
  have hC : Quotient.mk (parabolicCuspSetoid Δ) q = Quotient.mk (parabolicCuspSetoid Δ) p := by
    have h₀ : Quotient.mk (parabolicCuspSetoid D) (cuspClassPrimitive D c) = c := Quotient.out_eq c
    exact (Quotient.out_eq d).trans (congrArg (finiteCutCuspClassMap Δ F z hz) h₀).symm
  obtain ⟨δ,hδ⟩ := positive_cusp_generator_conj_of_class Δ p q
    (cuspClassFrame D c) (cuspClassFrame Δ d) (cuspClassShift D c) (cuspClassShift Δ d)
    (cuspClassShift_ne_zero Δ d) (cuspClassFrame_form D c) (cuspClassFrame_form Δ d) hC
  refine ⟨δ,?_⟩
  unfold positiveCuspPrimitive
  rw [map_positiveParabolicGenerator]
  exact hδ

end WP.V5.Local.MarkedReference
