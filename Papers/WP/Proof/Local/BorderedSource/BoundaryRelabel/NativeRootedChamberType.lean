import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCusps
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence
import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion

/-! Rooting an actual closed chamber in its own lifted plane coordinates
retains its finite factory genus, cusp count, and physical boundary count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

open PrimitiveAxisBridge ConvexDomain RegionCompletion MarkedCut OriginalBD

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ i ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ i).axis)
    (Ico 0 (Classes.length Δ i)))
  (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Classes.trace Δ i) (Classes.trace Δ j))

/-- The actual rooted native chamber has the full topological type of
the original ordered finite-cut factory component. -/
theorem rooted_chamber_type_eq_factory :
    let B := borderedGeometry Δ F z hz hf hs hd
    let B' := bordered Δ F hf hs hd (factoryVertex Δ F z hz)
    B.genus = B'.genus ∧ B.cusps = B'.cusps ∧ B.boundaries = B'.boundaries := by
  let v := factoryVertex Δ F z hz
  let w := GlobalFactory.lift Δ F v
  let hw := lift_mem Δ F v
  let B := borderedGeometry Δ F z hz hf hs hd
  let B' := bordered Δ F hf hs hd v
  have hCusp : B.cusps = B'.cusps :=
    component_cusp_card_of_sameImage Δ F F z w hz (factory_image_eq Δ F z hz)
  let E := (factoryPointTransport Δ F z hz).toHomeomorph.subtype
    (factoryPointTransport_boundary Δ F z hz)
  have hPi0 (y : _) : IsConnected (E ⁻¹' {y}) := by
    rw [show E ⁻¹' {y} = {E.symm y} by
      ext p
      exact E.eq_symm_apply.symm]
    exact isConnected_singleton
  have hBound : B.boundaries = B'.boundaries :=
    Nat.card_congr (E.isQuotientMap.isCoinducing.connectedComponentsHomeomorph hPi0).toEquiv
  have hImage : ambientComponentImage Δ F z = ambientComponentImage Δ F w :=
    factory_image_eq Δ F z hz
  have hArea : B.surface.area univ = B'.surface.area univ :=
    (canonical_area_interior Δ F z hz).symm.trans
      ((congrArg (OrbitSurface.area Δ) hImage).trans (canonical_area_interior Δ F w hw))
  have hEulerArea := congrArg ENNReal.toReal hArea
  rw [B.gauss_bonnet,B'.gauss_bonnet,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi * (B.negativeEuler:ℝ)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi * (B'.negativeEuler:ℝ))] at hEulerArea
  have hEuler := mul_left_cancel₀ (by positivity : (2*Real.pi:ℝ) ≠ 0) hEulerArea
  have hE : B.negativeEuler = B'.negativeEuler := by exact_mod_cast hEuler
  have hG₀ := B.euler_eq
  have hG₁ := B'.euler_eq
  rw [hCusp,hBound,hE] at hG₀
  change B.genus = B'.genus ∧ B.cusps = B'.cusps ∧ B.boundaries = B'.boundaries
  exact ⟨by omega,hCusp,hBound⟩

#print axioms rooted_chamber_type_eq_factory

end WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
