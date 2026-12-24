import Papers.WP.Proof.Local.Joint.FrameBase
import Papers.WP.Proof.Local.FrameRight.Quotient
import Papers.WP.Proof.External.FixedFrameHaar

/-! The original WP source frame measure, its actual area marginal, and
the actual deck group read in a quotient frame. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.Joint
open WP.V5.Local WP.V5.Local.Representation WP.External WP.External.HyperbolicPacking
open WP.V5.Local.TupleIntegral
open WP.V5.Local.FrameRight
universe u v w

/-- The original normalized frame law on each stable sample. In the
actual frame quotient the same frame projects to its uniform area root
and reads precisely the conjugate of its original deck group. -/
theorem original_wp_frame_area_root_law
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : AmbientRealization H} {hcomplete : CompleteAmbient A}
    (B : SourceBundle A hcomplete) (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    let Γ := B.group g n hs X
    frameMeasure Γ univ = ENNReal.ofReal (2*Real.pi*(2*(g:ℝ)-2+n)) ∧
      IsProbabilityMeasure (normalizedFrameMeasure Γ) ∧
      (normalizedFrameMeasure Γ).map (frameBase Γ) = areaRootLaw Γ ∧
      ∀ f a : PSL2,
        a ∈ (readFrameSurface Γ (frameProjection Γ f)).val.group ↔
          f*a*f⁻¹ ∈ Γ.val.group := by
  intro Γ
  refine ⟨(frameMeasure_univ Γ).trans (B.actualArea g n hs X),
    normalizedFrameMeasure_isProbability (B.cofiniteGroup g n hs X),frameBase_map_normalized Γ,?_⟩
  intro f a
  rw [readFrameSurface_projection]
  exact mem_frameConjugate f a Γ.val

end WP.V5.Local.Joint
