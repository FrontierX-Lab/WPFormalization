import Papers.WP.Proof.Spectral.Huang.UnmarkedOrbital.Parts
import Papers.WP.Proof.Local.BoundaryWords.SourceTraces
import Papers.WP.Proof.Critical.ShortConfigurationRecordingCutFibers
import Papers.WP.Proof.Geometry.ActualPantsSupportIdentification.FillingTransport
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects
import Papers.WP.Proof.External.PantsFamilyUniqueness

/-! Full actual boundary sets suffice for the orbital. Individual marked
peripheral labels are derived topologically, rather than assumed. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.UnmarkedOrbital
open Set Finset WP.External.HyperbolicPacking WP.External.PantsCluster
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.V5.Local.BoundaryWords WP.Critical.ShortConfiguration
open WP.V5.Stage1.PantsSupport WP.V5.Spectral

/-- Every actual boundary circle is matched as a WHOLE trace; labels and
boundary counts are not additional assumptions. -/
theorem boundary_trace_equiv {B E:BorderedGeometry.{u,v}}
    (R:BoundaryRealization B) (Q:BoundaryRealization E)
    (e:B.surface.Point≃ₜE.surface.Point)
    (hb:e '' intrinsicBoundary B=intrinsicBoundary E) :
    ∃s:Fin B.boundaries≃Fin E.boundaries,
      ∀i,e '' B.curves.trace (R.curve i)=E.curves.trace (Q.curve (s i)) := by
  apply finite_parts_homeomorph
    (fun i=>B.curves.trace (R.curve i)) (fun j=>E.curves.trace (Q.curve j))
    (fun i=>primitiveTrace_isCompact B (R.curve i))
    (fun j=>primitiveTrace_isCompact E (Q.curve j))
    (fun i=>primitive_trace_preconnected B (R.curve i))
    (fun j=>primitive_trace_preconnected E (Q.curve j))
    (fun i=>primitive_trace_nonempty B (R.curve i))
    (fun j=>primitive_trace_nonempty E (Q.curve j)) R.disjoint Q.disjoint e
  simpa only [R.cover,Q.cover] using hb

/-- Literal complement-component FullFilling is independent of boundary
labels once the whole intrinsic frontier has been identified. -/
theorem fullFilling_iff_boundary {B E:BorderedGeometry.{u,v}}
    (R:BoundaryRealization B) (Q:BoundaryRealization E)
    (e:PantsIsometry B E)
    (hb:e.point '' intrinsicBoundary B=intrinsicBoundary E)
    (a:B.curves.Primitive) :
    FullFilling B R a ↔ FullFilling E Q (e.primitive a) := by
  obtain ⟨s,hs⟩:=boundary_trace_equiv R Q e.point.toHomeomorph hb
  have hback (j:Fin E.boundaries):
      e.point.symm '' E.curves.trace (Q.curve j)=B.curves.trace (R.curve (s.symm j)):=by
    have h:=hs (s.symm j)
    rw [s.apply_symm_apply] at h
    change e.point '' B.curves.trace (R.curve (s.symm j))=E.curves.trace (Q.curve j) at h
    rw [←h]
    simp only [Set.image_image,e.point.symm_apply_apply,Set.image_id']
  constructor
  · exact fullFilling_of_homeomorph_trace e.point.toHomeomorph R Q s hs a (e.primitive a)
      (e.trace a).symm
  · intro hf
    have ht:e.point.symm '' E.curves.trace (e.primitive a)=B.curves.trace a:=by
      rw [e.trace]
      simp only [Set.image_image,e.point.symm_apply_apply,Set.image_id']
    exact fullFilling_of_homeomorph_trace e.point.symm.toHomeomorph Q R s.symm hback
      (e.primitive a) a ht hf

/-- Exact AH equality for all real tests and cutoffs, including every positive
repetition and the original length/sinh denominator. -/
theorem fillingOrbital_eq_boundary {h a k h' a' k':ℕ}
    {x:Fin k→ℝ} {y:Fin k'→ℝ}
    (S:HuangBorderedSurface.{u,v} h a k x)
    (U:HuangBorderedSurface.{u,v} h' a' k' y)
    (e:PantsIsometry S.model U.model)
    (hb:e.point '' intrinsicBoundary S.model=intrinsicBoundary U.model)
    (f:ℝ→ℝ) (T:ℝ) : huangFillingOrbital S f T=huangFillingOrbital U f T := by
  unfold huangFillingOrbital
  apply Finset.sum_equiv e.primitive
  · intro gamma
    simp only [Finset.mem_filter,S.model.curves.mem_short,U.model.curves.mem_short]
    change (S.model.curves.length gamma≤T ∧ FullFilling S.model S.boundary gamma) ↔
      (U.model.curves.length (e.primitive gamma)≤T ∧
        FullFilling U.model U.boundary (e.primitive gamma))
    rw [e.length,fullFilling_iff_boundary S.boundary U.boundary e hb gamma]
  · intro gamma _
    rw [e.length]

end WP.V5.UnmarkedOrbital
