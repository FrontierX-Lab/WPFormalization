import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCusps
import Papers.WP.Proof.Geometry.ActualRelativeExteriorConsequences.NativeCardinality

/-! The genus of the same actual geometric chamber is independent of
which lift and which finite cut presentation produced its closed model. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion

open PrimitiveAxisBridge ConvexDomain WP.External.HyperbolicPacking
open WP.V5.Stage1.ExteriorConsequences (connectedComponentsEquiv)

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hA : OrbitSurface.area Δ univ ≠ ⊤)
  (F G : Finset (Classes.Primitive Δ)) (x y : ℍ)
  (hx : x ∈ cutOpen Δ F) (hy : y ∈ cutOpen Δ G)
  (hsF : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hdF : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (hsG : ∀ c ∈ G, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hdG : ∀ c ∈ G, ∀ d ∈ G, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "P" => OriginalBD.borderedGeometry Δ F x hx hA hsF hdF
local notation "Q" => OriginalBD.borderedGeometry Δ G y hy hA hsG hdG

/-- Same-image transport preserves actual geometric genus by equality of
physical areas and bijective transport of cusp and boundary circles. -/
theorem genus_eq_of_same_ambientComponentImage
    (hImage : ambientComponentImage Δ F x = ambientComponentImage Δ G y) :
    (P).genus = (Q).genus := by
  obtain ⟨a,ha⟩ := exists_sameImageTransporter Δ F G x y hx hImage
  let e := (closedPieceConjugacy Δ F G x y a ha).toHomeomorph
  let eB := e.subtype (closedPieceConjugacy_boundary Δ F G x y a ha)
  have hBound : (P).boundaries = (Q).boundaries := Nat.card_congr (connectedComponentsEquiv eB)
  have hCusp : (P).cusps = (Q).cusps :=
    Nat.card_congr (componentCuspEquiv Δ F G x y a ha)
  have hArea : (P).surface.area univ = (Q).surface.area univ := by
    change canonicalArea (pieceGroup Δ F x) (pieceDomain Δ F x) univ =
      canonicalArea (pieceGroup Δ G y) (pieceDomain Δ G y) univ
    rw [←canonical_area_interior Δ F x hx,←canonical_area_interior Δ G y hy,hImage]
  have hAreaReal := congrArg ENNReal.toReal hArea
  rw [(P).gauss_bonnet,(Q).gauss_bonnet,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hAreaReal
  have hNeg := mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) hAreaReal
  have hP : ((P).negativeEuler : ℝ) + 2 = 2 * ((P).genus : ℝ) +
      ((P).cusps : ℝ) + ((P).boundaries : ℝ) := by exact_mod_cast (P).euler_eq
  have hQ : ((Q).negativeEuler : ℝ) + 2 = 2 * ((Q).genus : ℝ) +
      ((Q).cusps : ℝ) + ((Q).boundaries : ℝ) := by exact_mod_cast (Q).euler_eq
  rw [hBound,hCusp] at hP
  exact_mod_cast (show ((P).genus : ℝ) = ((Q).genus : ℝ) by linarith only [hNeg,hP,hQ])

end WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion
