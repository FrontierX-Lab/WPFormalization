import Papers.WP.Proof.Spectral.Huang.FullFillingTransport.LoopCuspTransport

/-! Full filling is transported from its literal complement-component and
proper-end definition. No filling/count/MI compatibility field is used. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.FullFillingTransportProof
open Set WP.External.HyperbolicPacking WP.External.PantsCluster
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry

variable {B E : BorderedGeometry.{u,v}}

lemma complement_component_image (e : PantsIsometry B E) (γ : B.curves.Primitive)
    (p : B.surface.Point) (hp : p ∉ B.curves.trace γ) :
    e.point '' curveComplementComponent B γ p=
      curveComplementComponent E (e.primitive γ) (e.point p) := by
  unfold curveComplementComponent
  have h:=e.point.toHomeomorph.image_connectedComponentIn (s:=(B.curves.trace γ)ᶜ) (x:=p) hp
  rw [e.point.toHomeomorph.image_compl] at h
  have hc : (e.point.toHomeomorph : B.surface.Point→E.surface.Point)=e.point := rfl
  rw [hc,←e.trace] at h
  exact h

def complementComponentHomeomorph (e : PantsIsometry B E) (γ : B.curves.Primitive)
    (p : B.surface.Point) (hp : p ∉ B.curves.trace γ) :
    curveComplementComponent B γ p ≃ₜ
      curveComplementComponent E (e.primitive γ) (e.point p) :=
  (e.point.toHomeomorph.image _).trans (Homeomorph.setCongr (complement_component_image e γ p hp))

lemma complementComponentHomeomorph_val (e : PantsIsometry B E) (γ : B.curves.Primitive)
    (p : B.surface.Point) (hp : p ∉ B.curves.trace γ)
    (x : curveComplementComponent B γ p) :
    (complementComponentHomeomorph e γ p hp x).val=e.point x.val := rfl

/-- Forward transport needs only the actual boundary-class correspondence,
not FullFilling preservation, a primitive count or a desired orbital identity. -/
theorem fullFilling_forward (e : PantsIsometry B E)
    (R : BoundaryRealization B) (Q : BoundaryRealization E)
    (jmap : Fin B.boundaries→Fin E.boundaries)
    (hj : ∀ j, e.primitive (R.curve j)=Q.curve (jmap j))
    (γ : B.curves.Primitive) (hfill : FullFilling B R γ) :
    FullFilling E Q (e.primitive γ) := by
  intro q hq
  let p:=e.point.symm q
  have hp : p ∉ B.curves.trace γ := by
    intro hp
    apply hq
    rw [e.trace]
    exact ⟨p,hp,e.point.apply_symm_apply q⟩
  have hqeq : e.point p=q := e.point.apply_symm_apply q
  let C:=complementComponentHomeomorph e γ p hp
  rw [←hqeq]
  rcases hfill p hp with hplane|hboundary|hcusp
  · left
    obtain ⟨hplane⟩:=hplane
    exact ⟨C.symm.trans hplane⟩
  · right; left
    obtain ⟨j,cyl,hcyl⟩:=hboundary
    refine ⟨jmap j,cyl.trans C,?_⟩
    change Set.range (fun z=>e.point (cyl (z,⟨0,by simp⟩)).val)=E.curves.trace (Q.curve (jmap j))
    rw [←hj j,e.trace]
    rw [←hcyl]
    exact Set.range_comp e.point (fun z=>(cyl (z,⟨0,by simp⟩)).val)
  · right; right
    obtain ⟨⟨cyl⟩,f,F,hF⟩:=hcusp
    refine ⟨⟨cyl.trans C⟩,mapClosedLoop e.point.toHomeomorph f,
      mapCuspEnd e.point.toHomeomorph f F,?_⟩
    rintro y ⟨z,rfl⟩
    have hz:=hF (Set.mem_range_self z)
    have he : e.point (F.map z)∈e.point '' curveComplementComponent B γ p :=
      ⟨F.map z,hz,rfl⟩
    rw [complement_component_image e γ p hp] at he
    exact he

/-- Genuine inverse isometry with its actual induced primitive and trace map. -/
def pantsIsometrySymm (e : PantsIsometry B E) : PantsIsometry E B where
  point := e.point.symm
  primitive := e.primitive.symm
  length := by
    intro γ
    simpa only [e.primitive.apply_symm_apply] using (e.length (e.primitive.symm γ)).symm
  trace := by
    intro γ
    have h:=e.trace (e.primitive.symm γ)
    rw [e.primitive.apply_symm_apply] at h
    rw [h]
    simp only [Set.image_image,e.point.symm_apply_apply,Set.image_id']

/-- The full complement/cylinder definition is invariant. The only supplied
boundary information is its literal induced primitive-class bijection. -/
theorem fullFilling_iff (e : PantsIsometry B E)
    (R : BoundaryRealization B) (Q : BoundaryRealization E)
    (jmap : Fin B.boundaries ≃ Fin E.boundaries)
    (hj : ∀ j, e.primitive (R.curve j)=Q.curve (jmap j))
    (γ : B.curves.Primitive) :
    FullFilling B R γ ↔ FullFilling E Q (e.primitive γ) := by
  constructor
  · exact fullFilling_forward e R Q jmap hj γ
  · intro hfill
    have hj' : ∀ j, (pantsIsometrySymm e).primitive (Q.curve j)=R.curve (jmap.symm j) := by
      intro j
      change e.primitive.symm (Q.curve j)=R.curve (jmap.symm j)
      apply e.primitive.injective
      rw [e.primitive.apply_symm_apply,hj,jmap.apply_symm_apply]
    have hback:=fullFilling_forward (pantsIsometrySymm e) Q R jmap.symm hj' (e.primitive γ) hfill
    change FullFilling B R (e.primitive.symm (e.primitive γ)) at hback
    rw [e.primitive.symm_apply_apply] at hback
    exact hback

end WP.V5.Spectral.FullFillingTransportProof
