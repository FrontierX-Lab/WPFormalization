import Papers.WP.Proof.Local.CutEdgeReindex.Orientation
import Papers.WP.Proof.Local.GenuineCutModuli.Objects

/-! The ORIGINAL positive physical length measure, not a normalized or
alternative product measure. This supplies the actual r! change of variables. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.CutEdgeReindex
open WP.V5.GenuineChildCut
variable {r s:ℕ}(e:Fin s≃Fin r)

def lengthVectorEquiv : (Fin r→ℝ)≃ᵐ(Fin s→ℝ) where
  toFun x:=x∘e
  invFun x:=x∘e.symm
  left_inv x:=by funext i;exact congrArg x (e.apply_symm_apply i)
  right_inv x:=by funext i;exact congrArg x (e.symm_apply_apply i)
  measurable_toFun:=Measurable.of_eval (fun i=>measurable_pi_apply (e i))
  measurable_invFun:=Measurable.of_eval (fun i=>measurable_pi_apply (e.symm i))

theorem lengthVectorEquiv_measurePreserving :
    MeasurePreserving (lengthVectorEquiv e) volume volume := by
  have h:=volume_measurePreserving_piCongrLeft (fun _:Fin s=>ℝ) e.symm
  have he:((MeasurableEquiv.piCongrLeft (fun _:Fin s=>ℝ) e.symm):
      (Fin r→ℝ)→(Fin s→ℝ))=lengthVectorEquiv e:=by
    funext x i
    simp [lengthVectorEquiv,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  rw [←he]
  exact h

def positiveLengthEquiv (e:Fin s≃Fin r) : PositiveLengths r≃ᵐPositiveLengths s where
  toFun x:=⟨x.val∘e,fun i=>x.property (e i)⟩
  invFun x:=⟨x.val∘e.symm,fun i=>x.property (e.symm i)⟩
  left_inv x:=by apply Subtype.ext;funext i;exact congrArg x.val (e.apply_symm_apply i)
  right_inv x:=by apply Subtype.ext;funext i;exact congrArg x.val (e.symm_apply_apply i)
  measurable_toFun:=by
    apply Measurable.subtype_mk
    exact Measurable.of_eval (fun i=>
      ((measurable_pi_apply (e i)).comp measurable_subtype_coe:
        Measurable (fun x:PositiveLengths r=>x.val (e i))))
  measurable_invFun:=by
    apply Measurable.subtype_mk
    exact Measurable.of_eval (fun i=>
      ((measurable_pi_apply (e.symm i)).comp measurable_subtype_coe:
        Measurable (fun x:PositiveLengths s=>x.val (e.symm i))))

theorem measurableSet_positive_lengths (r:ℕ) :
    MeasurableSet {x : (Fin r→ℝ) | ∀ i, (0:ℝ)<x i} :=
  by
    have h:MeasurableSet (⋂i:Fin r,{x:(Fin r→ℝ) | (0:ℝ)<x i}):=
      MeasurableSet.iInter (fun i=>measurableSet_lt
        (measurable_const:Measurable (fun _:(Fin r→ℝ)=>(0:ℝ))) (measurable_pi_apply i))
    convert h using 1
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]

/-- Actual comap measure preservation is proved via its genuine subtype
embedding. The default zero branch of an ill-defined comap is never used. -/
theorem positiveLengthEquiv_measurePreserving :
    MeasurePreserving (positiveLengthEquiv e)
      (positiveLengthMeasure (r:=r)) (positiveLengthMeasure (r:=s)) := by
  have hr:MeasurableEmbedding (Subtype.val:PositiveLengths r→(Fin r→ℝ)):=
    MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths r)
  have hs:MeasurableEmbedding (Subtype.val:PositiveLengths s→(Fin s→ℝ)):=
    MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths s)
  refine ⟨(positiveLengthEquiv e).measurable,?_⟩
  ext t ht
  rw [Measure.map_apply (positiveLengthEquiv e).measurable ht]
  unfold positiveLengthMeasure
  rw [hr.comap_apply,hs.comap_apply]
  have heq:(Subtype.val '' ((positiveLengthEquiv e) ⁻¹' t))=
      (lengthVectorEquiv e) ⁻¹' (Subtype.val '' t):=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨positiveLengthEquiv e y,hy,rfl⟩
    · rintro ⟨y,hy,hxy⟩
      have hx:∀i:Fin r,0<x i:=by
        intro i
        have h:=y.property (e.symm i)
        rw [hxy] at h
        change 0<x (e (e.symm i)) at h
        simpa only [e.apply_symm_apply] using h
      let z:PositiveLengths r:=⟨x,hx⟩
      have hz:positiveLengthEquiv e z=y:=Subtype.ext hxy.symm
      refine ⟨z,?_,rfl⟩
      change positiveLengthEquiv e z∈t
      rw [hz]
      exact hy
  rw [heq]
  exact (lengthVectorEquiv_measurePreserving e).measure_preimage_emb
    (lengthVectorEquiv e).measurableEmbedding _

def physicalBox (r:ℕ)(W:ℝ) : Set (PositiveLengths r):={x|∀i,x.val i≤W}

theorem positiveLengthEquiv_preimage_box (W:ℝ) :
    positiveLengthEquiv e ⁻¹' physicalBox s W=physicalBox r W := by
  ext x
  constructor
  · intro h i
    have hi:=h (e.symm i)
    change x.val (e (e.symm i))≤W at hi
    simpa only [e.apply_symm_apply] using hi
  · intro h i
    exact h (e i)

theorem positiveLengthEquiv_box_measurePreserving (W:ℝ) :
    MeasurePreserving (positiveLengthEquiv e)
      ((positiveLengthMeasure (r:=r)).restrict (physicalBox r W))
      ((positiveLengthMeasure (r:=s)).restrict (physicalBox s W)) := by
  have h:=(positiveLengthEquiv_measurePreserving e).restrict_preimage_emb
    (positiveLengthEquiv e).measurableEmbedding (physicalBox s W)
  rwa [positiveLengthEquiv_preimage_box] at h

end WP.V5.CutEdgeReindex
