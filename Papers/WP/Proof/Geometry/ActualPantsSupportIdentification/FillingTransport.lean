import Papers.WP.Proof.Geometry.ActualPantsSupportIdentification.CompletionTrace
import Papers.WP.Proof.Spectral.Huang.FullFillingTransport.LoopCuspTransport

/-! OWN literal filling transport for a single actual trace. Only the real
WHOLE point homeomorphism and complete physical boundary traces are needed;
there is no added primitive catalogue or filling-preservation interface. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Stage1.PantsSupport
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Spectral.FullFillingTransportProof

/-- Full connected components of the literal curve complements correspond. -/
theorem component_image_of_trace {B E : BorderedGeometry.{u,v}}
    (e : B.surface.Point ≃ₜ E.surface.Point)
    (a : B.curves.Primitive) (b : E.curves.Primitive)
    (ht : e '' B.curves.trace a = E.curves.trace b)
    (p : B.surface.Point) (hp : p ∉ B.curves.trace a) :
    e '' curveComplementComponent B a p = curveComplementComponent E b (e p) := by
  unfold curveComplementComponent
  have h := e.image_connectedComponentIn (s := (B.curves.trace a)ᶜ) (x := p) hp
  rw [e.image_compl,ht] at h
  exact h

/-- The original disk/physical boundary/proper cusp-cylinder alternatives
are transported on WHOLE components. No numerical cusp label occurs. -/
theorem fullFilling_of_homeomorph_trace {B E : BorderedGeometry.{u,v}}
    (e : B.surface.Point ≃ₜ E.surface.Point)
    (R : BoundaryRealization B) (Q : BoundaryRealization E)
    (jmap : Fin B.boundaries → Fin E.boundaries)
    (hj : ∀ j, e '' B.curves.trace (R.curve j) = E.curves.trace (Q.curve (jmap j)))
    (a : B.curves.Primitive) (b : E.curves.Primitive)
    (ht : e '' B.curves.trace a = E.curves.trace b)
    (hfill : FullFilling B R a) : FullFilling E Q b := by
  intro q hq
  let p := e.symm q
  have hp : p ∉ B.curves.trace a := by
    intro hpa
    apply hq
    rw [←ht]
    exact ⟨p,hpa,e.apply_symm_apply q⟩
  have hqeq : e p = q := e.apply_symm_apply q
  let C : curveComplementComponent B a p ≃ₜ curveComplementComponent E b (e p) :=
    (e.image _).trans (Homeomorph.setCongr (component_image_of_trace e a b ht p hp))
  rw [←hqeq]
  rcases hfill p hp with hplane | hboundary | hcusp
  · left
    obtain ⟨hplane⟩ := hplane
    exact ⟨C.symm.trans hplane⟩
  · right; left
    obtain ⟨j,cyl,hcyl⟩ := hboundary
    refine ⟨jmap j,cyl.trans C,?_⟩
    change Set.range (fun z => e (cyl (z,⟨0,by simp⟩)).val) =
      E.curves.trace (Q.curve (jmap j))
    rw [←hj j,←hcyl]
    exact Set.range_comp e (fun z => (cyl (z,⟨0,by simp⟩)).val)
  · right; right
    obtain ⟨⟨cyl⟩,f,F,hF⟩ := hcusp
    refine ⟨⟨cyl.trans C⟩,mapClosedLoop e f,mapCuspEnd e f F,?_⟩
    rintro y ⟨z,rfl⟩
    have hz := hF (Set.mem_range_self z)
    have he : e (F.map z) ∈ e '' curveComplementComponent B a p := ⟨F.map z,hz,rfl⟩
    rw [component_image_of_trace e a b ht p hp] at he
    exact he

end WP.V5.Stage1.PantsSupport
