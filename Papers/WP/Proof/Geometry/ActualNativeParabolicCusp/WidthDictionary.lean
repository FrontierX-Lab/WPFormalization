import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.NativeClassification
import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary
import Papers.WP.Proof.Local.UniversalCyclicModels.MatrixNormal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical Pointwise
namespace WP.V5.Stage1.NativeCusp
open Set _root_.Topology MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Critical.ShortConfiguration WP.Critical.PantsCluster
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open StrongTrace NativeFaces NativeFaceMetric CyclicMetric

/-- A genuine SL frame, not just a PSL name, normalizes the primitive
horizontal width to exactly +1 or -1. Its action therefore supplies real
unit-width cusp coordinates with both orientations retained. -/
theorem signed_unit_width_frame (P A : SL(2,ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) :
    ∃ (P1 : SL(2,ℝ)) (eps : ℝ), (eps=1 ∨ eps= -1) ∧
      (inFrame P1 A = unipotent eps ∨ inFrame P1 A = -unipotent eps) := by
  let r := Real.sqrt (1/|q|)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r^2 = 1/|q| := Real.sq_sqrt (by positivity)
  let D := WP.Geometry.HyperbolicModel.Axial.Classification.diagonalPair r r⁻¹ (mul_inv_cancel₀ hr.ne')
  let eps := r^2*q
  have hunit : eps=1 ∨ eps= -1 := by
    dsimp [eps]
    rw [hr2]
    by_cases hp : 0<q
    · left
      rw [abs_of_pos hp]
      field_simp
    · right
      have hn : q<0 := lt_of_le_of_ne (le_of_not_gt hp) hq
      rw [abs_of_neg hn]
      field_simp
  have hd : D*unipotent q*D⁻¹=unipotent eps :=
    WP.V5.Spectral.ParabolicPairProof.dilation_conjugate_A r hr.ne' q
  have he : inFrame (P*D⁻¹) A = D*(inFrame P A)*D⁻¹ := by unfold inFrame;group
  refine ⟨P*D⁻¹,eps,hunit,?_⟩
  rw [he]
  rcases hform with hh | hh
  · left
    rwa [hh] 
  · right
    rw [hh,←hd]
    apply Subtype.ext
    change D.val * (-(unipotent q).val) * D⁻¹.val = -(D.val * (unipotent q).val * D⁻¹.val)
    rw [Matrix.mul_neg,Matrix.neg_mul]

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "D" => FiniteCut.pieceDomain l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The WHOLE original proper end already avoids physical frontier,
proved from the genuine cylinder-open/interior theorem. In particular no
unproved cap/waist identification is used to obtain an ambient proper end. -/
theorem actual_cusp_end_disjoint_physical_frontier (C : Set (Q).model.surface.Point)
    (e : (LoopCircle × ℝ) ≃ₜ C) (f : ClosedLoop (Q).model.surface.Point)
    (E : CuspEndBoundedBy f) (hEC : range E.map ⊆ C) :
    Disjoint (J '' range E.map) (frontier (imageDomain K D)) := by
  rw [Set.disjoint_left]
  intro p hp hpF
  have hU := (actual_cusp_cylinder_open_interior B hc l s z hz N hN hNon C e).2.1
  have hSub : J '' C ⊆ imageDomain K D := by
    rintro q ⟨p,_hp,rfl⟩
    exact actual_full_orbit_mem_domain B hc l s z hz N hN hNon p
  exact hpF.2 ((interior_maximal hSub hU) (image_mono hEC hp))

/-- Complete actual cusp dictionary on the SAME native face: a genuine
nonidentity primitive parabolic generator, original signed SL width and
its true all-integer coordinate action, unit-width PSL normalization with
BOTH orientations, and the SAME Borel finite-area complete-quotient region
with exact physical area and local Poincare quotient metric. No actual
half-horoball shape or a Green/exhaustion estimate is asserted. -/
theorem actual_cusp_face_width_metric_area
    (c : graphFaces B hc l s z hz N hN hNon)
    (hC : IsCuspFillingCylinder (Q).model (graphFaceRegion B hc l s z hz N hN hNon c))
    (x : ℍ) (hx : OrbitSurface.projection K x ∈ J '' graphFaceRegion B hc l s z hz N hN hNon c) :
    let U := J '' graphFaceRegion B hc l s z hz N hN hNon c
    let H := componentGroup K U x
    let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H K (componentGroup_le K U x)
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H K (componentGroup_le K U x)
    ∃ δ : K, δ ≠ 1 ∧ |Matrix.trace (δ : SL(2,ℝ)).val| = 2 ∧
      (∀ η : K, ∀ m : ℕ, 2 ≤ m → η^m ≠ δ) ∧ H = Subgroup.zpowers (δ : SL(2,ℝ)) ∧
      ∃ (P : SL(2,ℝ)) (q : ℝ), q ≠ 0 ∧
        (inFrame P δ = unipotent q ∨ inFrame P δ = -unipotent q) ∧
        (∀ n : ℤ, ∀ w : ℍ, cuspCoordinates P ((δ : SL(2,ℝ))^n • w) =
          ((cuspCoordinates P w).1+n*q,(cuspCoordinates P w).2)) ∧
        (∃ C0 : PSL2,
          C0 * CyclicModels.projectSL (δ : SL(2,ℝ)) * C0⁻¹ = CyclicModels.projectSL (unipotent 1) ∨
          C0 * CyclicModels.projectSL (δ : SL(2,ℝ)) * C0⁻¹ = (CyclicModels.projectSL (unipotent 1))⁻¹) ∧
        (∃ (P1 : SL(2,ℝ)) (eps : ℝ), (eps=1 ∨ eps= -1) ∧
          (inFrame P1 δ = unipotent eps ∨ inFrame P1 δ = -unipotent eps) ∧
          ∀ n : ℤ, ∀ w : ℍ, cuspCoordinates P1 ((δ : SL(2,ℝ))^n • w) =
            ((cuspCoordinates P1 w).1+n*eps,(cuspCoordinates P1 w).2)) ∧
        MeasurableSet A ∧ OrbitSurface.area H A =
          (Q).model.surface.area (graphFaceRegion B hc l s z hz N hN hNon c) ∧
        OrbitSurface.area H A ≠ ⊤ ∧ SubgroupLoops.inclusion H K (componentGroup_le K U x) '' A = U ∧
        ∀ p : OrbitSurface H, ∃ r > 0,
          Isometry (fun q : Metric.ball p r => SubgroupLoops.inclusion H K (componentGroup_le K U x) q.val) := by
  obtain ⟨δ,hne,htr,hprim,hgroup⟩ := actual_cusp_region_primitive_parabolic B hc l s z hz N hN hNon _ hC x hx
  obtain ⟨P,q,hq,hform⟩ := exists_nonzero_parabolic_frame K δ ⟨hne,htr,hprim⟩
  have hpsl : CyclicModels.projectSL (δ : SL(2,ℝ)) ≠ 1 := by
    intro he
    have hfix := congrArg (fun g : PSL2 => g • UpperHalfPlane.I) he
    have hfix' : δ • UpperHalfPlane.I = UpperHalfPlane.I := by
      change (δ : SL(2,ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I
      simpa only [CyclicModels.projectSL,QuotientGroup.mk'_apply,WP.V5.Local.Representation.mk_smul,one_smul] using hfix
    exact hne (IsCancelSMul.eq_one_of_smul hfix')
  have hwidth := CyclicModels.parabolic_normal_form _ hpsl ⟨δ,rfl,htr⟩
  obtain ⟨P1,eps,heps,hform1⟩ := signed_unit_width_frame P δ q hq hform
  have hunit : ∃ (P1 : SL(2,ℝ)) (eps : ℝ), (eps=1 ∨ eps= -1) ∧
      (inFrame P1 δ = unipotent eps ∨ inFrame P1 δ = -unipotent eps) ∧
      ∀ n : ℤ, ∀ w : ℍ, cuspCoordinates P1 ((δ : SL(2,ℝ))^n • w) =
        ((cuspCoordinates P1 w).1+n*eps,(cuspCoordinates P1 w).2) :=
    ⟨P1,eps,heps,hform1,cuspCoordinates_zpow P1 δ eps hform1⟩
  obtain ⟨hA,harea,hfin,himage⟩ := actual_cylindrical_face_cover_area B hc l s z hz N hN hNon c (Or.inr hC) x hx
  refine ⟨δ,hne,htr,hprim,?_,P,q,hq,hform,?_,hwidth,hunit,hA,harea,hfin,himage,inclusion_local_isometry _ K _⟩
  · change (MulAction.stabilizer K (connectedComponentIn
      (OrbitSurface.projection K ⁻¹' (J '' graphFaceRegion B hc l s z hz N hN hNon c)) x)).map (K).subtype = _
    rw [hgroup,MonoidHom.map_zpowers]
    rfl
  · exact cuspCoordinates_zpow P δ q hform

end WP.V5.Stage1.NativeCusp
