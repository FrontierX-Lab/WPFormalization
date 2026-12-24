import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenReferencePantsGraphFrames
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSeamPhysicalPhase

/-! Fixed genuine pieces use the same inward orientations for every real
phase. The unnormalized directed sewing word changes by the actual axial
translation in arclength. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.RootedHolonomy.PositiveFrame
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar WP.RandomGeometry.PlanarCut
open WP.V5.BoundaryRelabelProposal

variable {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {P : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c)}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths x.val c)}
  {τ : Fin r → ℝ} (F : ReferencePantsGraphFrames D x P ρ τ)
  (hPrim : ∀ e j, prescribedReferenceCuffDeck D x P ρ e j ^ F.sign e j =
    physicalAxisTranslation (F.frame e j) (x.val e))

/-- Retain the same marked pieces, normalized signed primitive cuffs and
inward frames while choosing any real sewing phase on each named edge. -/
def withPhysicalPhase (u : Fin r → ℝ) : ReferencePantsGraphFrames D x P ρ u where
  frame := F.frame
  sign := F.sign
  motion e := oppositeSewingMotion (F.frame e 0) (F.frame e 1) (u e)
  sign_valid := F.sign_valid
  axis_exact := F.axis_exact
  inward := F.inward
  twist e := (actual_sew_in_frames_explicit (F.frame e 0) (F.frame e 1) (x.val e) (u e)).1
  period e k := by
    rw [hPrim,hPrim]
    exact (actual_sew_in_frames_explicit (F.frame e 0) (F.frame e 1) (x.val e) (u e)).2.2.2 k
  negative_crossing e :=
    (actual_sew_in_frames_explicit (F.frame e 0) (F.frame e 1) (x.val e) (u e)).2.2.1
  positive_crossing e :=
    (actual_sew_in_frames_explicit (F.frame e 0) (F.frame e 1) (x.val e) (u e)).2.1

/-- Returning to the original phase recovers the identical orientation-preserving sewing motion. -/
theorem withPhysicalPhase_motion_same (e : Fin r) :
    (F.withPhysicalPhase hPrim τ).motion e = F.motion e := by
  have hAxis : (fun z : ℍ => F.motion e • z) '' range (conjugateAxis (F.frame e 0)) =
      range (conjugateAxis (F.frame e 1)) := by
    ext z
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨τ e-t,(F.twist e t).symm⟩
    · rintro ⟨t,rfl⟩
      refine ⟨_,mem_range_self (τ e-t),?_⟩
      change F.motion e • conjugateAxis (F.frame e 0) (τ e-t) = conjugateAxis (F.frame e 1) t
      rw [F.twist,sub_sub_cancel]
  let p : ℍ := ⟨1 + Complex.I,by simp⟩
  let z := F.frame e 0 • p
  have hPos : 0 < ((F.frame e 0)⁻¹ • z).re := by
    change 0 < ((F.frame e 0)⁻¹ • (F.frame e 0 • p)).re
    rw [inv_smul_smul]
    norm_num [p]
  obtain ⟨s, hS, hPhase, _, _⟩ := original_opposite_seam_has_exact_real_phase
    (F.frame e 0) (F.frame e 1) (F.motion e) hAxis ⟨z,hPos,(F.positive_crossing e z).mp hPos⟩
  have he := (isometry_conjugateAxis (F.frame e 1)).injective
    ((hPhase 0).symm.trans (F.twist e 0))
  have hTime : s = τ e := by simpa only [sub_zero] using he
  change oppositeSewingMotion (F.frame e 0) (F.frame e 1) (τ e) = F.motion e
  rw [hTime] at hS
  exact hS.symm

/-- The original complete framed sewing is recovered at its initial phase. -/
theorem withPhysicalPhase_same : F.withPhysicalPhase hPrim τ = F := by
  have hMotion := funext (F.withPhysicalPhase_motion_same hPrim)
  cases F
  simp only [withPhysicalPhase] at hMotion ⊢
  cases hMotion
  rfl

theorem continuous_withPhysicalPhase_motion (e : Fin r) :
    Continuous fun u : Fin r → ℝ => (F.withPhysicalPhase hPrim u).motion e :=
  continuous_opposite_sewing_motion continuous_const continuous_const (continuous_apply e)

/-- The original forward physical seam changes by precisely its signed
arclength, in the original normalized physical frame. -/
theorem withPhysicalPhase_motion_difference (s t : Fin r → ℝ) (e : Fin r) :
    (F.withPhysicalPhase hPrim t).motion e =
      physicalAxisTranslation (F.frame e 1) (t e - s e) *
        (F.withPhysicalPhase hPrim s).motion e := by
  let P₀ := F.frame e 0
  let P₁ := F.frame e 1
  change project (P₁ * (diagonal (t e) * quarterTurn) * P₀⁻¹) =
    project (P₁ * diagonal (t e - s e) * P₁⁻¹) *
      project (P₁ * (diagonal (s e) * quarterTurn) * P₀⁻¹)
  rw [← map_mul]
  congr 1
  calc
    _ = P₁ * ((diagonal (t e - s e) * diagonal (s e)) * quarterTurn) * P₀⁻¹ := by
      rw [← diagonal_add,sub_add_cancel]
    _ = _ := by group

theorem withPhysicalPhase_forward_difference
    (q : Fin D.components → (Fin r → ℝ) → PSL2)
    (s t : Fin r → ℝ) (e : Fin r) :
    let a := D.edgeVertex (e, 0)
    let b := D.edgeVertex (e, 1)
    (F.withPhysicalPhase hPrim t).forward (fun c => q c t) e =
      (q b t * (q b s)⁻¹) *
        (q b s * physicalAxisTranslation (F.frame e 1) (t e - s e) * (q b s)⁻¹) *
        (F.withPhysicalPhase hPrim s).forward (fun c => q c s) e *
        (q a t * (q a s)⁻¹)⁻¹ := by
  dsimp only
  rw [forward,F.withPhysicalPhase_motion_difference hPrim s t e,forward]
  group

/-- Along an unchanged tree edge, the actual placement change is common
to both endpoints. This uses the literal named edge, including multiedges. -/
theorem withPhysicalPhase_placement_ratio_of_unchanged_tree_edge
    (q : Fin D.components → (Fin r → ℝ) → PSL2)
    (s t : Fin r → ℝ) (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin r)
    (hLabel : ∀ e, edgePair D (label e) = e.val)
    (hTree : ∀ e u,
      q (D.edgeVertex (label e, 1)) u * (F.withPhysicalPhase hPrim u).motion (label e) =
        q (D.edgeVertex (label e, 0)) u)
    {a b : Fin D.components} (hAB : T.Adj a b)
    (hSame : t (label ⟨s(a, b), T.mem_edgeSet.mpr hAB⟩) =
      s (label ⟨s(a, b), T.mem_edgeSet.mpr hAB⟩)) :
    q a t * (q a s)⁻¹ = q b t * (q b s)⁻¹ := by
  let e : T.edgeSet := ⟨s(a, b), T.mem_edgeSet.mpr hAB⟩
  let i := label e
  have hMotion : (F.withPhysicalPhase hPrim t).motion i =
      (F.withPhysicalPhase hPrim s).motion i := by
    change oppositeSewingMotion _ _ (t i) = oppositeSewingMotion _ _ (s i)
    rw [show t i = s i from hSame]
  have hEq : q (D.edgeVertex (i, 0)) t * (q (D.edgeVertex (i, 0)) s)⁻¹ =
      q (D.edgeVertex (i, 1)) t * (q (D.edgeVertex (i, 1)) s)⁻¹ := by
    dsimp only [i] at hMotion ⊢
    rw [← hTree e t, ← hTree e s, hMotion]
    group
  obtain ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ := Sym2.eq_iff.mp (hLabel e)
  · change D.edgeVertex (i, 0) = a at h₀
    change D.edgeVertex (i, 1) = b at h₁
    rwa [h₀,h₁] at hEq
  · change D.edgeVertex (i, 0) = b at h₀
    change D.edgeVertex (i, 1) = a at h₁
    rw [h₀,h₁] at hEq
    exact hEq.symm

/-- A real phase change on an edge excluded from the chosen tree leaves
all its placed vertex groups pointwise fixed and shifts one literal seam. -/
theorem withPhysicalPhase_single_non_tree_edge
    (q : Fin D.components → (Fin r → ℝ) → PSL2)
    (s t : Fin r → ℝ) (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin r)
    (hT : T.Connected) (hLabel : ∀ e, edgePair D (label e) = e.val)
    (hTree : ∀ e u,
      q (D.edgeVertex (label e, 1)) u * (F.withPhysicalPhase hPrim u).motion (label e) =
        q (D.edgeVertex (label e, 0)) u)
    (root : Fin D.components) (hRoot : ∀ u, q root u = 1)
    (i : Fin r) (hExcluded : ∀ e, label e ≠ i) (hSame : ∀ j, j ≠ i → t j = s j) :
    (∀ c, q c t = q c s) ∧
      (F.withPhysicalPhase hPrim t).forward (fun c => q c t) i =
        (q (D.edgeVertex (i, 1)) s * physicalAxisTranslation (F.frame i 1) (t i - s i) *
          (q (D.edgeVertex (i, 1)) s)⁻¹) *
          (F.withPhysicalPhase hPrim s).forward (fun c => q c s) i := by
  have hFixed (c : Fin D.components) : q c t = q c s := by
    have hPath := hT.preconnected root c
    rw [SimpleGraph.reachable_iff_reflTransGen] at hPath
    have he : q root t * (q root s)⁻¹ = q c t * (q c s)⁻¹ := by
      induction hPath with
      | refl => rfl
      | tail _ h ih =>
          exact ih.trans (F.withPhysicalPhase_placement_ratio_of_unchanged_tree_edge hPrim
            q s t T label hLabel hTree h (hSame _ (hExcluded _)))
    rw [hRoot s,hRoot t,inv_one,mul_one] at he
    exact mul_inv_eq_one.mp he.symm
  refine ⟨hFixed,?_⟩
  rw [F.withPhysicalPhase_forward_difference hPrim q s t i]
  simp [hFixed]

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
