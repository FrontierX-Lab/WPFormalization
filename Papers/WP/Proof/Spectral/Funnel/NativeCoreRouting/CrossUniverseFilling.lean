import Papers.WP.Proof.Geometry.ActualPantsSupportIdentification.FillingTransport

/-! OWN universe-correct full-complement transport. The original native WP
point and primitive universes need not equal the literal small SL core's.
Every WHOLE disk, physical boundary and proper closed cusp alternative is
transported, with no filling-preservation field or statistical premise. The
previous sealed same-universe owners and their full types/bodies are unchanged. -/
noncomputable section
set_option autoImplicit false
universe u v w z
namespace WP.V5.Spectral.NativeCoreRouting
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Spectral.FullFillingTransportProof

lemma complement_image_across {B : BorderedGeometry.{u,v}} {E : BorderedGeometry.{w,z}}
    (e : B.surface.Point ≃ₜ E.surface.Point) (a : B.curves.Primitive) (b : E.curves.Primitive)
    (ht : e '' B.curves.trace a=E.curves.trace b)
    (p : B.surface.Point) (hp : p∉B.curves.trace a) :
    e '' curveComplementComponent B a p=curveComplementComponent E b (e p) := by
  unfold curveComplementComponent
  have h := e.image_connectedComponentIn (s := (B.curves.trace a)ᶜ) (x := p) hp
  rw [e.image_compl,ht] at h
  exact h

/-- Full literal filling across independent point and primitive universes.
The geometric inputs are the actual WHOLE homeomorphism, its single full
curve trace and actual physical-circle maps. No desired output is a field. -/
theorem fullFilling_of_homeomorph_trace_across
    {B : BorderedGeometry.{u,v}} {E : BorderedGeometry.{w,z}}
    (e : B.surface.Point ≃ₜ E.surface.Point)
    (R : BoundaryRealization B) (Q : BoundaryRealization E)
    (jmap : Fin B.boundaries→Fin E.boundaries)
    (hj : ∀ j,e '' B.curves.trace (R.curve j)=E.curves.trace (Q.curve (jmap j)))
    (a : B.curves.Primitive) (b : E.curves.Primitive)
    (ht : e '' B.curves.trace a=E.curves.trace b)
    (hf : FullFilling B R a) : FullFilling E Q b := by
  intro q hq
  let p := e.symm q
  have hp : p∉B.curves.trace a := by
    intro hpa
    apply hq
    rw [←ht]
    exact ⟨p,hpa,e.apply_symm_apply q⟩
  have hqeq : e p=q := e.apply_symm_apply q
  let C : curveComplementComponent B a p ≃ₜ curveComplementComponent E b (e p) :=
    (e.image _).trans (Homeomorph.setCongr (complement_image_across e a b ht p hp))
  rw [←hqeq]
  rcases hf p hp with hd | hb | hc
  · left
    obtain ⟨hd⟩ := hd
    exact ⟨C.symm.trans hd⟩
  · right; left
    obtain ⟨j,cyl,hcyl⟩ := hb
    refine ⟨jmap j,cyl.trans C,?_⟩
    change Set.range (fun t=>e (cyl (t,⟨0,by simp⟩)).val)=E.curves.trace (Q.curve (jmap j))
    rw [←hj j,←hcyl]
    exact Set.range_comp e (fun t=>(cyl (t,⟨0,by simp⟩)).val)
  · right; right
    obtain ⟨⟨cyl⟩,f,F,hF⟩ := hc
    refine ⟨⟨cyl.trans C⟩,mapClosedLoop e f,mapCuspEnd e f F,?_⟩
    rintro y ⟨t,rfl⟩
    have h : e (F.map t) ∈ e '' curveComplementComponent B a p :=
      ⟨F.map t,hF (Set.mem_range_self t),rfl⟩
    rw [complement_image_across e a b ht p hp] at h
    exact h

end WP.V5.Spectral.NativeCoreRouting
