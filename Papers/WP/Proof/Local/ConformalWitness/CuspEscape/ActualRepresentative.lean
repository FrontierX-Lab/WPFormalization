import Papers.WP.Proof.Local.ConformalWitness.CuspEscape.CompactHeight
import Papers.WP.Proof.Local.ConformalWitness.ParabolicLoops.ActualHorocycle

/-! Actual high representatives of the SAME original parabolic free class,
chosen to avoid a true compact set by the original closed-tail embedding. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.CuspEscape

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.ParabolicLoops

/-- Every interval parameter at ANY real logarithmic height in the original
cyclic quotient coordinates. No arbitrary curve model is substituted. -/
theorem horizontalLoop_cylinder_parameter (Gamma : Subgroup SL(2, ℝ)) (gamma : Gamma)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
    (Y : ℝ) (t : unitInterval) :
    (horizontalLoop Gamma gamma P q hact (Real.exp Y) (Real.exp_pos _)).map t =
      actualCylinderInclusion Gamma gamma P q hform ((((t : ℝ) * q : ℝ) : AddCircle q), Y) := by
  let E := parabolicQuotientHomeomorph P gamma q hform
  let z := P • ParabolicDeformation.horizontal q (Real.exp Y) (Real.exp_pos _) (t : ℝ)
  have hc : E (OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) z) =
      ((((t : ℝ) * q : ℝ) : AddCircle q), Y) := by
    rw [parabolicQuotientHomeomorph_projection]
    change ((((P⁻¹ • z).re : ℝ) : AddCircle q), Real.log (P⁻¹ • z).im) = _
    dsimp only [z]
    rw [inv_smul_smul]
    change ((((t : ℝ) * q : ℝ) : AddCircle q), Real.log (Real.exp Y)) = _
    rw [Real.log_exp]
  change cuspInclusion Gamma gamma (OrbitSurface.projection _ z) =
    cuspInclusion Gamma gamma (E.symm _)
  rw [← hc, E.symm_apply_apply]

/-- WHOLE original circle parameters agree with the chosen actual height
section of the SAME old unbounded closed cusp tail. -/
theorem horizontalLoop_tail_height_graph (Gamma : Subgroup SL(2, ℝ)) (gamma : Gamma)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
    (e Y : ℝ) (hY : cuspCutHeight q e ≤ Y) (z : LoopCircle) :
    (horizontalLoop Gamma gamma P q hact (Real.exp Y) (Real.exp_pos _)).circleMap z =
      actualClosedTail Gamma gamma P q hform e
        (signedCircle q hq z, ⟨Y, by change cuspCutHeight q e ≤ Y; exact hY⟩) := by
  induction z using Quot.ind with
  | _ t =>
    rw [signedCircle_parameter]
    exact horizontalLoop_cylinder_parameter Gamma gamma P q hform hact Y t

/-- A true high closed-tail circle avoids ANY supplied actual compact set.
No compactness of the whole surface/end and no disjointness field is used. -/
theorem high_horizontal_circle_avoids_compact (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] (gamma : Gamma)
    (hgamma : gamma ∈ primitiveParabolics Gamma) (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
    (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
    (K : Set (OrbitSurface Gamma)) (hK : IsCompact K) :
    ∃ (Y : ℝ) (hY : cuspCutHeight q (1 / 8) ≤ Y),
      let L := horizontalLoop Gamma gamma P q hact (Real.exp Y) (Real.exp_pos _)
      IsClosedEmbedding L.circleMap ∧ L.Simple ∧ Disjoint K L.trace ∧
      (∀ p : AddCircle q × Ici (cuspCutHeight q (1 / 8)), Y ≤ p.2.val →
        actualClosedTail Gamma gamma P q hform (1 / 8) p ∉ K) ∧
      ∀ z : LoopCircle, L.circleMap z = actualClosedTail Gamma gamma P q hform (1 / 8)
        (signedCircle q hq z, ⟨Y, by change cuspCutHeight q (1 / 8) ≤ Y; exact hY⟩) := by
  let T := actualClosedTail Gamma gamma P q hform (1 / 8)
  have hT : IsClosedEmbedding T := actualClosedTail_isClosedEmbedding Gamma gamma hgamma
    P q hform hq (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨Y, hYhigh, hEsc⟩ := closed_strip_escapes_compact (cuspCutHeight q (1 / 8)) T hT K hK
  have hY : cuspCutHeight q (1 / 8) ≤ Y := hYhigh.le
  let L := horizontalLoop Gamma gamma P q hact (Real.exp Y) (Real.exp_pos _)
  let i : LoopCircle → AddCircle q × Ici (cuspCutHeight q (1 / 8)) :=
    fun z => (signedCircle q hq z, ⟨Y, hY⟩)
  have hGraph (z : LoopCircle) : L.circleMap z = T (i z) :=
    horizontalLoop_tail_height_graph Gamma gamma P q hq hform hact (1 / 8) Y hY z
  have hC : IsClosedEmbedding L.circleMap := by
    apply L.circleMap.continuous.isClosedEmbedding
    intro x y hxy
    have hh : i x = i y := hT.injective ((hGraph x).symm.trans (hxy.trans (hGraph y)))
    exact (signedCircle q hq).injective (congrArg Prod.fst hh)
  have hDis : Disjoint K L.trace := by
    apply Set.disjoint_left.mpr
    rintro x hxK ⟨t, rfl⟩
    have hMap := hGraph (Quot.mk loopCircleEndpoint t)
    change L.map t = T (i (Quot.mk loopCircleEndpoint t)) at hMap
    exact hEsc (i (Quot.mk loopCircleEndpoint t)) le_rfl (hMap ▸ hxK)
  exact ⟨Y, hY, hC,
    WP.V5.Local.ConformalWitness.LoopSeparation.simple_of_circleMap_injective _ hC.injective,
    hDis, hEsc, hGraph⟩

/-- One consumption of the ORIGINAL simple parabolic lift supplies its SAME
frame/period and a genuinely embedded freely-homotopic representative avoiding
K. Whole height-section graphs, original gamma and actual tail are retained. -/
theorem simple_parabolic_representative_avoids_compact (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hsimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : OrbitSurface.projection Gamma ∘ F = f.map)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0) (hne : gamma ≠ 1)
    (hpar : |Matrix.trace (gamma : SL(2, ℝ)).val| = 2)
    (K : Set (OrbitSurface Gamma)) (hK : IsCompact K) :
    ∃ (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
      (hform : inFrame P gamma = unipotent q ∨ inFrame P gamma = -unipotent q)
      (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z))
      (Y : ℝ) (hY : cuspCutHeight q (1 / 8) ≤ Y),
      let L := horizontalLoop Gamma gamma P q hact (Real.exp Y) (Real.exp_pos _)
      gamma ∈ primitiveParabolics Gamma ∧
      IsClosedEmbedding (actualClosedTail Gamma gamma P q hform (1 / 8)) ∧
      f.FreelyHomotopic L ∧ IsClosedEmbedding L.circleMap ∧ L.Simple ∧ Disjoint K L.trace ∧
      (∀ p : AddCircle q × Ici (cuspCutHeight q (1 / 8)), Y ≤ p.2.val →
        actualClosedTail Gamma gamma P q hform (1 / 8) p ∉ K) ∧
      ∀ z : LoopCircle, L.circleMap z = actualClosedTail Gamma gamma P q hform (1 / 8)
        (signedCircle q hq z, ⟨Y, by change cuspCutHeight q (1 / 8) ≤ Y; exact hY⟩) := by
  obtain ⟨hprim, P, q, hq, hform, hact, hHom⟩ :=
    simple_parabolic_horizontal_representatives Gamma f hsimple F hF gamma hend hne hpar
  have hgamma : gamma ∈ primitiveParabolics Gamma := ⟨hne, hpar, hprim⟩
  obtain ⟨Y, hY, hC, hSimple, hDis, hEsc, hGraph⟩ :=
    high_horizontal_circle_avoids_compact Gamma gamma hgamma P q hq hform hact K hK
  exact ⟨P, q, hq, hform, hact, Y, hY, hgamma,
    actualClosedTail_isClosedEmbedding Gamma gamma hgamma P q hform hq (1 / 8)
      (by norm_num) (by norm_num), hHom _ (Real.exp_pos _), hC, hSimple, hDis, hEsc, hGraph⟩

/-- The original continuous loop's ACTUAL compact trace is an allowed K;
no assumed disjoint representative is passed to this theorem. -/
theorem simple_parabolic_representative_disjoint_trace (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hsimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : OrbitSurface.projection Gamma ∘ F = f.map)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0) (hne : gamma ≠ 1)
    (hpar : |Matrix.trace (gamma : SL(2, ℝ)).val| = 2) :
    ∃ (P : SL(2, ℝ)) (q : ℝ)
      (hact : ∀ z : ℍ, (gamma : SL(2, ℝ)) • (P • z) = P • (unipotent q • z)) (Y : ℝ),
      let L := horizontalLoop Gamma gamma P q hact (Real.exp Y) (Real.exp_pos _)
      f.FreelyHomotopic L ∧ IsClosedEmbedding L.circleMap ∧ L.Simple ∧ Disjoint f.trace L.trace := by
  obtain ⟨P, q, _, _, hact, Y, _, _, _, hh, hc, hs, hd, _, _⟩ :=
    simple_parabolic_representative_avoids_compact Gamma f hsimple F hF gamma hend hne hpar
      f.trace (isCompact_range f.map.continuous)
  exact ⟨P, q, hact, Y, hh, hc, hs, hd⟩

end WP.V5.Local.ConformalWitness.CuspEscape
