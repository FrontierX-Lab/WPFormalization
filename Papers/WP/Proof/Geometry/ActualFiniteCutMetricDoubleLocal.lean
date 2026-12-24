import Papers.WP.Proof.Geometry.ConvexDomainMetricBoundaryGerms
import Papers.WP.Proof.Geometry.ActualFiniteCutPrimitiveGeometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "B" => boundary Γ C

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
/-- The gluing locus is exactly the original physical boundary of the same metric Q. -/
theorem finiteCut_physicalBoundary_closed : IsClosed B :=
  isClosed_frontier.preimage continuous_subtype_val

/-- The natural metric gluing of two copies of the SAME Q along its original boundary.
Nonempty boundary is the honest branch condition, never a fabricated instance. -/
def finiteCutMetricDouble (hB : (B).Nonempty) : Type := by
  letI : Nonempty B := hB.to_subtype
  exact Metric.GlueSpace (Φ := (Subtype.val : B → Space Γ C))
    (Ψ := (Subtype.val : B → Space Γ C)) isometry_subtype_coe isometry_subtype_coe

instance finiteCutMetricDouble_metric (hB : (B).Nonempty) :
    MetricSpace (finiteCutMetricDouble Δ F z hB) := by
  letI : Nonempty B := hB.to_subtype
  dsimp only [finiteCutMetricDouble]
  infer_instance

def finiteCutDoubleLeft (hB : (B).Nonempty) :
    Space Γ C → finiteCutMetricDouble Δ F z hB := by
  letI : Nonempty B := hB.to_subtype
  exact Metric.toGlueL (Φ := (Subtype.val : B → Space Γ C))
    (Ψ := (Subtype.val : B → Space Γ C)) isometry_subtype_coe isometry_subtype_coe

def finiteCutDoubleRight (hB : (B).Nonempty) :
    Space Γ C → finiteCutMetricDouble Δ F z hB := by
  letI : Nonempty B := hB.to_subtype
  exact Metric.toGlueR (Φ := (Subtype.val : B → Space Γ C))
    (Ψ := (Subtype.val : B → Space Γ C)) isometry_subtype_coe isometry_subtype_coe

omit [IsCancelSMul Δ ℍ] in
/-- Both original copies embed with their entire original metric, not only locally. -/
theorem finiteCut_double_isometries (hB : (B).Nonempty) :
    Isometry (finiteCutDoubleLeft Δ F z hB) ∧
      Isometry (finiteCutDoubleRight Δ F z hB) := by
  let : Nonempty B := hB.to_subtype
  exact ⟨Metric.toGlueL_isometry isometry_subtype_coe isometry_subtype_coe,
    Metric.toGlueR_isometry isometry_subtype_coe isometry_subtype_coe⟩

omit [IsCancelSMul Δ ℍ] in
/-- Every point of the original physical boundary is glued to its SAME point. -/
theorem finiteCut_double_boundary_triangle (hB : (B).Nonempty) (b : B) :
    finiteCutDoubleLeft Δ F z hB b.val =
      finiteCutDoubleRight Δ F z hB b.val := by
  let : Nonempty B := hB.to_subtype
  exact congrFun (Metric.toGlue_commute (Φ := (Subtype.val : B → Space Γ C))
    (Ψ := (Subtype.val : B → Space Γ C)) isometry_subtype_coe isometry_subtype_coe) b

/-- Normal finite-cut data construct genuine metric geodesic halfball germs at EVERY
original physical point. Both whole isometric inclusions keep the original projection
and agree on its original boundary. No cross-seam full-ball chart is asserted. -/
theorem exists_finiteCut_metric_double_boundary_germ (hB : (B).Nonempty)
    (p : (Q).Point) (hp : p ∈ B) :
    ∃ (x : ℍ) (P : SL(2, ℝ)) (r : ℝ) (left : Bool), 0 < r ∧
      OrbitSurface.projection Γ x = p.val ∧
      x ∈ range (conjugateAxis P) ∧ range (conjugateAxis P) ⊆ frontier C ∧
      (∀ y ∈ ball x r, y ∈ C ↔ y ∈ frameHalfspace P left) ∧
      (∀ y ∈ ball x r, y ∈ frontier C ↔ y ∈ range (conjugateAxis P)) ∧
      Isometry (fun y : ↥(ball x r ∩ C) => (Q).project y.val) ∧
      range (fun y : ↥(ball x r ∩ C) => (Q).project y.val) = ball p r ∧
      Isometry (fun y : ↥(ball x r ∩ C) =>
        finiteCutDoubleLeft Δ F z hB ((Q).project y.val)) ∧
      Isometry (fun y : ↥(ball x r ∩ C) =>
        finiteCutDoubleRight Δ F z hB ((Q).project y.val)) ∧
      (ball x r ∩ C) ∪ frameReflection P '' (ball x r ∩ C) = ball x r ∧
      (ball x r ∩ C) ∩ frameReflection P '' (ball x r ∩ C) =
        ball x r ∩ range (conjugateAxis P) ∧
      (∀ y : ↥(ball x r ∩ C), ((Q).project y.val).val = OrbitSurface.projection Γ y.val) ∧
      ∀ y ∈ ball x r, y ∈ frontier C →
        finiteCutDoubleLeft Δ F z hB ((Q).project y) =
          finiteCutDoubleRight Δ F z hB ((Q).project y) := by
  obtain ⟨x, hxC, hxp⟩ := p.property
  have hx : x ∈ frontier C := by
    rw [← preimage_frontier Γ C (pieceDomain_invariant Δ F z)]
    change OrbitSurface.projection Γ x ∈ frontier (imageDomain Γ C)
    rw [hxp]
    exact hp
  have hzI : z ∈ interior C :=
    component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)
  obtain ⟨P, r, left, hr, hxP, hP, hhalf, hfront, hmetric, himage, hcover, hmeet⟩ :=
    exists_metric_boundary_germ Γ C z (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) (pieceDomain_geodesicallyConvex Δ F z) hzI
      (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) x hx
  have hmap : (fun y : ↥(ball x r ∩ C) => (Q).project y.val) =
      (fun y : ↥(ball x r ∩ C) => restrictedProjection Γ C ⟨y.val, y.property.2⟩) := by
    funext y
    exact projection_of_mem Γ C _ y.val y.property.2
  have hmetricQ : Isometry (fun y : ↥(ball x r ∩ C) => (Q).project y.val) := by
    rw [hmap]
    exact hmetric
  have hcenter : restrictedProjection Γ C ⟨x, (pieceDomain_closed Δ F z).frontier_subset hx⟩ = p :=
    Subtype.ext hxp
  have himageQ : range (fun y : ↥(ball x r ∩ C) => (Q).project y.val) = ball p r := by
    rw [hmap, himage, hcenter]
  have hboth := finiteCut_double_isometries Δ F z hB
  refine ⟨x, P, r, left, hr, hxp, hxP, hP, hhalf, hfront, hmetricQ, himageQ,
    hboth.1.comp hmetricQ, hboth.2.comp hmetricQ, hcover, hmeet, ?_, ?_⟩
  · intro y
    exact finiteCutQuotientSurface_project_value Δ hf F hs hd z hz y.val y.property.2
  · intro y _hy hyfront
    have hyC := (pieceDomain_closed Δ F z).frontier_subset hyfront
    have hyB : (Q).project y ∈ B := by
      change ((Q).project y).val ∈ frontier (imageDomain Γ C)
      rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz y hyC]
      change y ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
      rw [preimage_frontier Γ C (pieceDomain_invariant Δ F z)]
      exact hyfront
    exact finiteCut_double_boundary_triangle Δ F z hB ⟨(Q).project y, hyB⟩

end WP.Geometry.HyperbolicModel.FiniteCut
