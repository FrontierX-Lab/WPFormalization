import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSeamPhysicalPhase
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedGraphPhysicalRetwist
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphAxes

/-! An already present set of actual sewing maps determines precisely
the real retwist of the original framed prescribed pieces. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicBoundary WP.V5.RootedHolonomy.PositiveFrame

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ)

/-- The actual prescribed sewing map has the exact matrix normal form
for its two fixed inward frames and its full real phase. -/
theorem actual_prescribed_motion_normal_form (e : Fin r) :
    F.motion e = project (F.frame e 1 * (diagonal (τ e) * quarterTurn) * (F.frame e 0)⁻¹) := by
  have hAxis : (fun z : ℍ => F.motion e • z) '' range (conjugateAxis (F.frame e 0)) =
      range (conjugateAxis (F.frame e 1)) := by
    ext z
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨τ e-t,(F.twist e t).symm⟩
    · rintro ⟨t,rfl⟩
      refine ⟨_,mem_range_self (τ e-t),?_⟩
      change F.motion e • conjugateAxis (F.frame e 0) (τ e-t) = _
      rw [F.twist,sub_sub_cancel]
  let p : ℍ := ⟨1 + Complex.I,by simp⟩
  let z := F.frame e 0 • p
  have hPos : 0 < ((F.frame e 0)⁻¹ • z).re := by
    change 0 < ((F.frame e 0)⁻¹ • (F.frame e 0 • p)).re
    rw [inv_smul_smul]
    norm_num [p]
  obtain ⟨s,hS,hPhase,_,_⟩ := original_opposite_seam_has_exact_real_phase (F.frame e 0) (F.frame e 1)
    (F.motion e) hAxis ⟨z,hPos,(F.positive_crossing e z).mp hPos⟩
  have he : s = τ e := by
    have h := (isometry_conjugateAxis (F.frame e 1)).injective
      ((hPhase 0).symm.trans (F.twist e 0))
    simpa only [sub_zero] using h
  rw [he] at hS
  exact hS

/-- Read every prescribed relative displacement back from actual
opposite-side sewing elements which carry the original framed axes. -/
theorem actual_prescribed_inverse_phases (a : Fin r → PSL2)
    (hAxes : ∀ e, (fun z : ℍ => a e • z) '' range (conjugateAxis (F.frame e 0)) =
      range (conjugateAxis (F.frame e 1)))
    (hOpp : ∀ e, ∃ z : ℍ, 0 < ((F.frame e 0)⁻¹ • z).re ∧ ((F.frame e 1)⁻¹ • (a e • z)).re < 0) :
    ∃ u : Fin r → ℝ, ∀ e, (F.physicalRetwist u).motion e = a e := by
  have h (e : Fin r) := original_opposite_seam_has_exact_real_phase (F.frame e 0) (F.frame e 1)
    (a e) (hAxes e) (hOpp e)
  choose p hP _ _ _ using h
  let u (e : Fin r) := p e - τ e
  refine ⟨u,fun e => ?_⟩
  have he := (F.physicalRetwist u).actual_prescribed_motion_normal_form e
  change (F.physicalRetwist u).motion e =
    project (F.frame e 1 * (diagonal (τ e + (p e-τ e)) * quarterTurn) * (F.frame e 0)⁻¹) at he
  rw [show τ e + (p e-τ e) = p e by ring] at he
  exact he.trans (hP e).symm

#print axioms actual_prescribed_motion_normal_form
#print axioms actual_prescribed_inverse_phases

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
