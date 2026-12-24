import Papers.WP.Proof.Topology.PlanarJordan
import Papers.WP.Proof.Geometry.OnePointMobiusTopology
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! A proper embedded line separates the plane via the native Jordan theorem. -/

noncomputable section

open Set Metric Topology OnePoint Filter
open scoped Topology

namespace WP.V5.Stage1.FGCore

open WP.Geometry.OnePointMobiusTopology

private def realOnePointCircle : OnePoint ℝ ≃ₜ sphere (0 : ℂ) 1 := by
  let A := onePointEquivSphereOfFinrankEq (ι := Fin 2) (V := ℝ) (by simp)
  let B := Complex.orthonormalBasisOneI.repr.symm
  let e := B.toHomeomorph.subtype (p := fun z => z ∈ sphere 0 1)
      (q := fun z : ℂ => z ∈ sphere 0 1) (by
        intro z
        rw [mem_sphere,mem_sphere]
        change dist z 0 = 1 ↔ dist (B z) 0 = 1
        rw [←B.map_zero,B.isometry.dist_eq])
  exact A.trans e

private def planeToFiniteOnePoint : ℂ ≃ₜ range ((↑) : ℂ → OnePoint ℂ) :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph

private theorem compactify_line_with_finite_image (f : ℝ → ℂ) (hf : IsClosedEmbedding f)
    (q : ℂ) (hq : q ∉ range f) :
    ∃ G : C(OnePoint ℝ,ℂ), Function.Injective G ∧
      ∀ t : OnePoint ℝ, ((G t : ℂ) : OnePoint ℂ) = poleHomeomorph q (OnePoint.map f t) := by
  let F := (poleHomeomorph q) ∘ OnePoint.map f
  have hMap : Continuous (OnePoint.map f) := OnePoint.continuous_map hf.continuous (by
    simpa only [coclosedCompact_eq_cocompact] using hf.tendsto_cocompact)
  have hF : Continuous F := (poleHomeomorph q).continuous.comp hMap
  have hFinite (t : OnePoint ℝ) : F t ∈ range ((↑) : ℂ → OnePoint ℂ) := by
    by_contra hNot
    have hNe : OnePoint.map f t ≠ (q : OnePoint ℂ) := by
      cases t with
      | infty => exact (coe_ne_infty q).symm
      | coe t =>
        simp only [OnePoint.map_some]
        exact fun h => hq ⟨t,OnePoint.coe_injective h⟩
    have hInf : F t = ∞ := OnePoint.notMem_range_coe_iff.mp hNot
    change poleHomeomorph q (OnePoint.map f t) = ∞ at hInf
    rw [poleHomeomorph_eq_action] at hInf
    exact (pole_action_ne_infty q (OnePoint.map f t) hNe) hInf
  let y (t : OnePoint ℝ) : range ((↑) : ℂ → OnePoint ℂ) := ⟨F t,hFinite t⟩
  let G : C(OnePoint ℝ,ℂ) := ⟨planeToFiniteOnePoint.symm ∘ y,
    planeToFiniteOnePoint.symm.continuous.comp (hF.subtype_mk _)⟩
  have hg (t : OnePoint ℝ) : ((G t : ℂ) : OnePoint ℂ) = F t :=
    congrArg Subtype.val (planeToFiniteOnePoint.apply_symm_apply (y t))
  have hMapInj : Function.Injective (OnePoint.map f) := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact False.elim ((coe_ne_infty _).symm h)
    · exact False.elim (coe_ne_infty _ h)
    · exact congrArg OnePoint.some (hf.injective (OnePoint.coe_injective h))
  refine ⟨G,?_ ,hg⟩
  intro a b h
  apply hMapInj
  apply (poleHomeomorph q).injective
  exact (hg a).symm.trans ((congrArg (fun w : ℂ => (w : OnePoint ℂ)) h).trans (hg b))

private theorem line_extension_to_sphere (f : ℝ → ℂ) (hf : IsClosedEmbedding f)
    (q : ℂ) (hq : q ∉ range f) :
    ∃ E : OnePoint ℂ ≃ₜ OnePoint ℂ, ∀ t : OnePoint ℝ,
      E (((realOnePointCircle t).val : ℂ) : OnePoint ℂ) = OnePoint.map f t := by
  obtain ⟨G,hG,hDef⟩ := compactify_line_with_finite_image f hf q hq
  let g : C(sphere (0 : ℂ) 1,ℂ) := ⟨G ∘ realOnePointCircle.symm,
    G.continuous.comp realOnePointCircle.symm.continuous⟩
  obtain ⟨e,he⟩ := WP.Topology.PlanarJordan.extend_circle g
    (hG.comp realOnePointCircle.symm.injective)
  let E := e.onePointCongr.trans (poleHomeomorph q).symm
  refine ⟨E,fun t => ?_⟩
  apply (poleHomeomorph q).injective
  change (poleHomeomorph q) ((poleHomeomorph q).symm
    ((e (realOnePointCircle t).val : ℂ) : OnePoint ℂ)) = _
  rw [(poleHomeomorph q).apply_symm_apply,he]
  change ((G (realOnePointCircle.symm (realOnePointCircle t)) : ℂ) : OnePoint ℂ) = _
  rw [realOnePointCircle.symm_apply_apply,hDef]

/-- A properly embedded line with a point outside its range is
straightened by a genuine homeomorphism of the same plane. -/
theorem proper_line_plane_straightening (f : ℝ → ℂ) (hf : IsClosedEmbedding f)
    (q : ℂ) (hq : q ∉ range f) :
    ∃ H : ℂ ≃ₜ ℂ, ∀ t : ℝ, H (t : ℂ) = f t := by
  let s : ℝ → ℂ := fun t => t
  have hs : IsClosedEmbedding s := Complex.isometry_ofReal.isClosedEmbedding
  have hI : Complex.I ∉ range s := by
    intro h
    obtain ⟨t,ht⟩ := h
    have htI := congrArg Complex.im ht
    simp [s] at htI
  obtain ⟨E,hE⟩ := line_extension_to_sphere f hf q hq
  obtain ⟨S,hS⟩ := line_extension_to_sphere s hs Complex.I hI
  let J := S.symm.trans E
  have hJ (t : OnePoint ℝ) : J (OnePoint.map s t) = OnePoint.map f t := by
    change E (S.symm (OnePoint.map s t)) = OnePoint.map f t
    rw [←hS t,S.symm_apply_apply,hE]
  have hFix : J ∞ = ∞ := hJ ∞
  let Jf := J.subtype (p := fun z => z ∈ range ((↑) : ℂ → OnePoint ℂ))
    (q := fun z => z ∈ range ((↑) : ℂ → OnePoint ℂ)) (by
      intro z
      apply not_iff_not.mp
      rw [OnePoint.notMem_range_coe_iff,OnePoint.notMem_range_coe_iff,
        ←hFix,J.injective.eq_iff,hFix])
  let H := (planeToFiniteOnePoint.trans Jf).trans planeToFiniteOnePoint.symm
  refine ⟨H,fun t => ?_⟩
  apply OnePoint.coe_injective
  change ((planeToFiniteOnePoint.symm (Jf (planeToFiniteOnePoint (t : ℂ))) : ℂ) :
    OnePoint ℂ) = _
  have hx := congrArg Subtype.val
    (planeToFiniteOnePoint.apply_symm_apply (Jf (planeToFiniteOnePoint (t : ℂ))))
  exact hx.trans (hJ (t : OnePoint ℝ))

end WP.V5.Stage1.FGCore
