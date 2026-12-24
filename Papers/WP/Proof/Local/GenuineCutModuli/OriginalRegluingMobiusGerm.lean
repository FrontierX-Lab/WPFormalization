import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRegluingTransport
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMobiusProjectionGerm

/-! One true chamber comparison supplies an original oriented covering
chart for the ambient geodesic regluing homeomorphism. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Filter _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open WP.Topology WP.Geometry.HyperbolicCusps PrimitiveAxisBridge MarkedCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open ConvexDomain FiniteCut.GlobalFactory
open WP.External.ShortFillingGeometry

variable (Δ Λ : Subgroup SL(2,ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  {n k m l : ℕ}
  (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ i, Set.InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (eta : Fin l → Classes.Primitive Λ) (ji : Function.Injective eta)
  (js : ∀ i, Set.InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ (eta i)).axis)
    (Ico 0 (Classes.length Λ (eta i))))
  (jd : ∀ i j, i ≠ j → Disjoint (Classes.trace Λ (eta i)) (Classes.trace Λ (eta j)))
  (jf : OrbitSurface.area Λ univ ≠ ⊤) (γ : Fin m ≃ ParabolicCuspClass Λ)

local notation "S" => Pieces Δ κ hi hs hd hf β
local notation "T" => Pieces Λ eta ji js jd jf γ
local notation "s" => side Δ κ hi hs hd hf β
local notation "t" => side Λ eta ji js jd jf γ
local notation "A" => PairStep Δ κ hi hs hd hf β
local notation "B" => PairStep Λ eta ji js jd jf γ

variable (f : Pieces Δ κ hi hs hd hf β ≃ₜ Pieces Λ eta ji js jd jf γ)
  (e : Fin k ≃ Fin l) (sign : Fin k → Equiv.Perm (Fin 2))
  (phase : ∀ i : Fin k, AddCircle (Classes.length Δ (κ i)) ≃ₜ AddCircle (Classes.length Λ (eta (e i))))

/-- A single identified Möbius germ inside one chamber orients the lift
of the actual finite geodesic regluing on the whole original surface. -/
theorem actual_regluing_transport_oriented_mobius_germ
    (hSide : ∀ i j p, f (s i j p) = t (e i) (sign i j) (phase i p))
    (c : Fin (cutData Δ κ hi hs hd hf β).components)
    (d : Fin (cutData Λ eta ji js jd jf γ).components)
    (q : PSL2) (x : ℍ)
    (hLocal : ∀ᶠ z in 𝓝 x,
      ∃ (hz : z ∈ pieceDomain Δ (orderedCut Δ κ)
        (lift Δ (orderedCut Δ κ) ((componentEquiv Δ κ hi hs hd hf β).symm c)))
        (hw : q • z ∈ pieceDomain Λ (orderedCut Λ eta)
          (lift Λ (orderedCut Λ eta) ((componentEquiv Λ eta ji js jd jf γ).symm d))),
        f ⟨c,restrictedProjection _ _ ⟨z,hz⟩⟩ = ⟨d,restrictedProjection _ _ ⟨q • z,hw⟩⟩) :
    ∃ (G : ℍ ≃ₜ ℍ) (M : Δ ≃* Λ), IsotopicToIdentity G ∧
      (∀ᶠ z in 𝓝 x, G z = q • z) ∧
      (∀ z, OrbitSurface.projection Λ (G z) =
        actualRegluingTransport Δ Λ κ hi hs hd hf β eta ji js jd jf γ f e sign phase hSide
          (OrbitSurface.projection Δ z)) ∧
      ∀ (a : Δ) z, G (a • z) = M a • G z := by
  let H := actualRegluingTransport Δ Λ κ hi hs hd hf β eta ji js jd jf γ f e sign phase hSide
  have hG : ∀ᶠ z in 𝓝 x, OrbitSurface.projection Λ (q • z) = H (OrbitSurface.projection Δ z) := by
    filter_upwards [hLocal] with z h
    obtain ⟨hz,hw,h⟩ := h
    let p : S := ⟨c,restrictedProjection _ _ ⟨z,hz⟩⟩
    let p' : T := ⟨d,restrictedProjection _ _ ⟨q • z,hw⟩⟩
    have hp : ambientPoint Δ κ hi hs hd hf β p = OrbitSurface.projection Δ z := rfl
    have hp' : ambientPoint Λ eta ji js jd jf γ p' = OrbitSurface.projection Λ (q • z) := rfl
    rw [← hp,← hp',actualRegluingTransport_ambientPoint,h]
  exact original_oriented_SL_quotient_lift_of_mobius_germ Δ Λ H q x hG

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
