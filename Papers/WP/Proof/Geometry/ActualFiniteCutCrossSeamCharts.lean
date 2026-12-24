import Papers.WP.Proof.Geometry.MetricDoubleCrossSeamChart

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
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

/-- Every actual physical seam point has an entire true hyperbolic ball isometry chart
on the SAME metric double. Its whole map/inverse use the original Q.project and L/R. -/
theorem exists_actual_finiteCut_cross_seam_chart (hB : (B).Nonempty)
    (p : (Q).Point) (hp : p ∈ B) :
    ∃ (x : ℍ) (P : SL(2, ℝ)) (R : ℝ) (left : Bool) (ρ : ℝ),
      0 < R ∧ 0 < ρ ∧ 4 * ρ < R ∧ ρ = R / 8 ∧
      OrbitSurface.projection Γ x = p.val ∧
      x ∈ range (conjugateAxis P) ∧ range (conjugateAxis P) ⊆ frontier C ∧
      (∀ y ∈ ball x R, y ∈ C ↔ y ∈ frameHalfspace P left) ∧
      (∀ y ∈ ball x R, y ∈ frontier C ↔ y ∈ range (conjugateAxis P)) ∧
      Isometry (fun y : ↥(ball x R ∩ C) => (Q).project y.val) ∧
      range (fun y : ↥(ball x R ∩ C) => (Q).project y.val) = ball p R ∧
      (∀ u ∈ C, ((Q).project u).val = OrbitSurface.projection Γ u) ∧
      ∃ E : ball x ρ ≃ᵢ ball (finiteCutDoubleLeft Δ F z hB p) ρ,
        (fun y : ball x ρ => (E y).val) =
          (fun y : ball x ρ => if y.val ∈ C then
            finiteCutDoubleLeft Δ F z hB ((Q).project y.val) else
            finiteCutDoubleRight Δ F z hB ((Q).project (frameReflection P y.val))) ∧
        (∀ (w : ball (finiteCutDoubleLeft Δ F z hB p) ρ) (y : ball x ρ),
          E.symm w = y ↔ w.val = if y.val ∈ C then
            finiteCutDoubleLeft Δ F z hB ((Q).project y.val) else
            finiteCutDoubleRight Δ F z hB ((Q).project (frameReflection P y.val))) ∧
        ∀ y : ball x ρ, y.val ∈ range (conjugateAxis P) →
          (E y).val = finiteCutDoubleLeft Δ F z hB ((Q).project y.val) ∧
          finiteCutDoubleLeft Δ F z hB ((Q).project y.val) =
            finiteCutDoubleRight Δ F z hB ((Q).project y.val) := by
  let : Nonempty B := hB.to_subtype
  obtain ⟨x, P, R, left, hR, hxp, hxaxis, hP, hhalf, hfront, hmetric, himage,
    _hleft, _hright, _hcover, _hmeet, _hproject, _htriangle⟩ :=
    exists_finiteCut_metric_double_boundary_germ Δ hf F hs hd z hz hB p hp
  let ρ := R / 8
  have hρ : 0 < ρ := div_pos hR (by norm_num)
  have hsmall : 4 * ρ < R := by dsimp only [ρ]; linarith
  have hxC := WP.Geometry.MetricDouble.CrossSeam.axis_mem_domain C P x R left hhalf x
    (mem_ball_self hR) hxaxis
  have hcenter : (Q).project x = p := by
    apply Subtype.ext
    rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x hxC]
    exact hxp
  have hrange : range (fun y : ↥(ball x R ∩ C) => (Q).project y.val) =
      ball ((Q).project x) R := by rw [hcenter]; exact himage
  have hboundary (y : ℍ) (hy : y ∈ ball x R) (hyC : y ∈ C) :
      (Q).project y ∈ B ↔ y ∈ range (conjugateAxis P) := by
    have hb : (Q).project y ∈ B ↔ y ∈ frontier C := by
      change ((Q).project y).val ∈ frontier (imageDomain Γ C) ↔ y ∈ frontier C
      rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz y hyC]
      change y ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) ↔ _
      rw [preimage_frontier Γ C (pieceDomain_invariant Δ F z)]
    exact hb.trans (hfront y hy)
  refine ⟨x, P, R, left, ρ, hR, hρ, hsmall, rfl, hxp, hxaxis, hP, hhalf, hfront,
    hmetric, himage, ?_, ?_⟩
  · intro u hu
    exact finiteCutQuotientSurface_project_value Δ hf F hs hd z hz u hu
  · rw [← hcenter]
    let E := WP.Geometry.MetricDouble.CrossSeam.seamChart B C (Q).project P x R left
      hxaxis hR hhalf hmetric hrange hboundary ρ hρ hsmall
    have hforward := WP.Geometry.MetricDouble.CrossSeam.seamChart_whole_forward B C
      (Q).project P x R left hxaxis hR hhalf hmetric hrange hboundary ρ hρ hsmall
    refine ⟨E, hforward, ?_, ?_⟩
    · intro w y
      exact WP.Geometry.MetricDouble.CrossSeam.seamChart_inverse_graph B C (Q).project P x R
        left hxaxis hR hhalf hmetric hrange hboundary ρ hρ hsmall w y
    · intro y hyaxis
      have hρR : ρ < R := by linarith
      have hraw := WP.Geometry.MetricDouble.CrossSeam.seamRawMap_axis B C (Q).project P x R
        left hhalf hboundary y.val (ball_subset_ball hρR.le y.property) hyaxis
      exact ⟨(congrFun hforward y).trans hraw.1, hraw.2⟩

end WP.Geometry.HyperbolicModel.FiniteCut
