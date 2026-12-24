import Papers.WP.Proof.Local.TwoRootLeadingWeighted.Coordinates
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.Stage1.TwoRootWeighted
open Set MeasureTheory WP.V5.Local WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
open WP.V5.Stage1.PairSourceWeight WP.V5.RootRegularity

def splitReal (k1 k2 : ℕ) : (Fin (k1+k2)→ℝ) ≃ᵐ ((Fin k1→ℝ)×(Fin k2→ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (k1+k2)=>ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k1 ⊕ Fin k2=>ℝ))

theorem splitReal_apply (k1 k2 : ℕ) (x : Fin (k1+k2)→ℝ) :
    splitReal k1 k2 x=(fun i=>x (Fin.castAdd k2 i),fun i=>x (Fin.natAdd k1 i)) := rfl

theorem splitReal_measurePreserving (k1 k2 : ℕ) :
    MeasurePreserving (splitReal k1 k2) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k1 ⊕ Fin k2=>ℝ)).comp
    (MeasurePreserving.symm _
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (k1+k2)=>ℝ) finSumFinEquiv))

def splitPositive (k1 k2 : ℕ) : PositiveLengths (k1+k2) ≃ᵐ (PositiveLengths k1×PositiveLengths k2) where
  toFun x := (⟨fun i=>x.val (Fin.castAdd k2 i),fun i=>x.property _⟩,
    ⟨fun i=>x.val (Fin.natAdd k1 i),fun i=>x.property _⟩)
  invFun x := ⟨Fin.append x.1.val x.2.val,by
    intro i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [Fin.append_left] using x.1.property i
    · simpa only [Fin.append_right] using x.2.property i⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;> simp
  right_inv x := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> simp
  measurable_toFun := by
    apply Measurable.prodMk
    · apply Measurable.subtype_mk
      exact Measurable.of_eval (fun i=>(measurable_pi_apply _).comp measurable_subtype_coe)
    · apply Measurable.subtype_mk
      exact Measurable.of_eval (fun i=>(measurable_pi_apply _).comp measurable_subtype_coe)
  measurable_invFun := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [Fin.append_left,Function.comp_def] using
        ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst))
    · simpa only [Fin.append_right,Function.comp_def] using
        ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd))

private theorem positive_embed_mp (k : ℕ) :
    MeasurePreserving (Subtype.val : PositiveLengths k→(Fin k→ℝ))
      positiveLengthMeasure (volume.restrict {x : Fin k→ℝ | ∀i,0<x i}) :=
  ⟨measurable_subtype_coe,map_comap_subtype_coe (measurableSet_positive_lengths k) volume⟩

theorem positive_measure_sigmaFinite (k : ℕ) : SigmaFinite (positiveLengthMeasure (r:=k)) := by
  have h : SigmaFinite ((positiveLengthMeasure (r:=k)).map Subtype.val) := by
    rw [(positive_embed_mp k).map_eq]
    infer_instance
  exact SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable h

/-- The two positive slot blocks carry their actual product Lebesgue measure. -/
theorem splitPositive_measurePreserving (k1 k2 : ℕ) :
    MeasurePreserving (splitPositive k1 k2) positiveLengthMeasure
      ((positiveLengthMeasure (r:=k1)).prod (positiveLengthMeasure (r:=k2))) := by
  let := positive_measure_sigmaFinite k1
  let := positive_measure_sigmaFinite k2
  let e := Prod.map (Subtype.val : PositiveLengths k1→(Fin k1→ℝ))
    (Subtype.val : PositiveLengths k2→(Fin k2→ℝ))
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths k1)).prodMap
      (MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths k2))
  have hprod := (positive_embed_mp k1).prod (positive_embed_mp k2)
  rw [Measure.prod_restrict] at hprod
  have hpre : (splitReal k1 k2) ⁻¹'
      ({x : Fin k1→ℝ | ∀i,0<x i} ×ˢ {x : Fin k2→ℝ | ∀i,0<x i}) =
      {x : Fin (k1+k2)→ℝ | ∀i,0<x i} := by
    ext x
    simp only [mem_preimage,splitReal_apply,mem_prod,mem_ofPred_eq]
    constructor
    · intro h i
      exact Fin.addCases h.1 h.2 i
    · intro h
      exact ⟨fun i=>h _,fun i=>h _⟩
  have hreal := (splitReal_measurePreserving k1 k2).restrict_preimage_emb
    (splitReal k1 k2).measurableEmbedding
    ({x : Fin k1→ℝ | ∀i,0<x i} ×ˢ {x : Fin k2→ℝ | ∀i,0<x i})
  rw [hpre] at hreal
  refine ⟨(splitPositive k1 k2).measurable,he.map_injective ?_⟩
  rw [Measure.map_map he.measurable (splitPositive k1 k2).measurable]
  have hcomp : e ∘ splitPositive k1 k2 = splitReal k1 k2 ∘ Subtype.val := rfl
  rw [hcomp,←Measure.map_map (splitReal k1 k2).measurable measurable_subtype_coe,
    (positive_embed_mp (k1+k2)).map_eq,hreal.map_eq]
  exact hprod.map_eq.symm

theorem splitPositive_box_measurePreserving (k1 k2 : ℕ) (W : ℝ) :
    MeasurePreserving (splitPositive k1 k2)
      ((positiveLengthMeasure (r:=k1+k2)).restrict (physicalBox (k1+k2) W))
      (((positiveLengthMeasure (r:=k1)).restrict (physicalBox k1 W)).prod
        ((positiveLengthMeasure (r:=k2)).restrict (physicalBox k2 W))) := by
  let := positive_measure_sigmaFinite k1
  let := positive_measure_sigmaFinite k2
  have hpre : (splitPositive k1 k2) ⁻¹' (physicalBox k1 W ×ˢ physicalBox k2 W)=
      physicalBox (k1+k2) W := by
    ext x
    constructor
    · rintro ⟨h0,h1⟩ i
      exact Fin.addCases h0 h1 i
    · intro h
      exact ⟨fun i=>h _,fun i=>h _⟩
  have h := (splitPositive_measurePreserving k1 k2).restrict_preimage_emb
    (splitPositive k1 k2).measurableEmbedding (physicalBox k1 W ×ˢ physicalBox k2 W)
  rw [hpre,←Measure.prod_restrict] at h
  exact h

/-- The literal first/second source vectors of the SAME original physical
array have independent product measure precisely because leading pairs vanish. -/
theorem actual_joint_box_measurePreserving {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hp : p.pairs=∅) (W : ℝ) :
    MeasurePreserving (fun y=>(firstSourceLengths p y,secondSourceLengths p y))
      ((positiveLengthMeasure (r:=Fintype.card p.Edge)).restrict
        (physicalBox (Fintype.card p.Edge) W))
      (((positiveLengthMeasure (r:=k1)).restrict (physicalBox k1 W)).prod
        ((positiveLengthMeasure (r:=k2)).restrict (physicalBox k2 W))) :=
  (splitPositive_box_measurePreserving k1 k2 W).comp (actual_slot_box_measurePreserving p hp W)

theorem actual_joint_measurableEmbedding {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hp : p.pairs=∅) :
    MeasurableEmbedding (fun y=>(firstSourceLengths p y,secondSourceLengths p y)) :=
  (splitPositive k1 k2).measurableEmbedding.comp (actual_slot_measurableEmbedding p hp)

end WP.V5.Stage1.TwoRootWeighted
