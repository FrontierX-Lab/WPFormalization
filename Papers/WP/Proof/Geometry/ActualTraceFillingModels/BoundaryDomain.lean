import Papers.WP.Proof.Geometry.ActualTraceFillingModels.DiskDomain
import Mathlib.Topology.Algebra.Group.Basic

/-! Full closed annulus plus ray coordinates, retaining the physical endpoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.TraceModels
open Set WP.External.ShortLoopStraighteningGeometry

def intervalReverse : C(unitInterval,Ray) :=
  ⟨fun t => ⟨1-t.val,sub_nonneg.mpr t.property.2⟩,by fun_prop⟩

lemma intervalReverse_isClosedEmbedding : _root_.Topology.IsClosedEmbedding intervalReverse := by
  apply intervalReverse.continuous.isClosedEmbedding
  intro t u he
  apply Subtype.ext
  have h := congrArg (fun r : Ray => r.val) he
  change 1-t.val=1-u.val at h
  linarith

def rayShift : C(Ray,Ray) := ⟨fun t => ⟨1+t.val,by
  change 0 ≤ 1+t.val
  have ht : 0 ≤ t.val := t.property
  linarith⟩,by fun_prop⟩

lemma rayShift_isClosedEmbedding : _root_.Topology.IsClosedEmbedding rayShift := by
  apply _root_.Topology.IsClosedEmbedding.of_comp _root_.Topology.IsEmbedding.subtypeVal
  have h0 : IsClosed (Ici (0 : ℝ)) := isClosed_Ici
  have h : _root_.Topology.IsClosedEmbedding (fun t : Ray => (1+t.val : ℝ)) :=
    (Homeomorph.addLeft (1 : ℝ)).isClosedEmbedding.comp h0.isClosedEmbedding_subtypeVal
  exact h

def boundaryOuter (r : LoopCircle ≃ₜ LoopCircle) : LoopCircle × unitInterval → LoopCircle × Ray :=
  Prod.map r.symm intervalReverse

def boundaryInner : LoopCircle × Ray → LoopCircle × Ray := Prod.map id rayShift

lemma boundaryOuter_isClosedEmbedding (r : LoopCircle ≃ₜ LoopCircle) :
    _root_.Topology.IsClosedEmbedding (boundaryOuter r) :=
  r.symm.isClosedEmbedding.prodMap intervalReverse_isClosedEmbedding

lemma boundaryInner_isClosedEmbedding : _root_.Topology.IsClosedEmbedding boundaryInner :=
  _root_.Topology.IsClosedEmbedding.id.prodMap rayShift_isClosedEmbedding

lemma boundary_cover (r : LoopCircle ≃ₜ LoopCircle) :
    Set.range (boundaryOuter r) ∪ Set.range boundaryInner = univ := by
  ext p
  constructor
  · intro _
    exact mem_univ _
  · intro _
    have hp0 : 0 ≤ p.2.val := p.2.property
    by_cases hp : p.2.val ≤ 1
    · left
      refine ⟨(r p.1,⟨1-p.2.val,by constructor <;> linarith⟩),?_⟩
      apply Prod.ext
      · exact r.symm_apply_apply _
      · apply Subtype.ext
        change 1-(1-p.2.val)=p.2.val
        ring
    · right
      refine ⟨(p.1,⟨p.2.val-1,by change 0 ≤ p.2.val-1;linarith⟩),?_⟩
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change 1+(p.2.val-1)=p.2.val
        ring

lemma boundary_cross (r : LoopCircle ≃ₜ LoopCircle)
    (x : LoopCircle × unitInterval) (y : LoopCircle × Ray) :
    boundaryOuter r x = boundaryInner y ↔ x.1=r y.1 ∧ x.2.val=0 ∧ y.2.val=0 := by
  constructor
  · intro h
    have hc := congrArg Prod.fst h
    have ht := congrArg (fun p : LoopCircle × Ray => p.2.val) h
    change r.symm x.1=y.1 at hc
    change 1-x.2.val=1+y.2.val at ht
    have hcircle : x.1=r y.1 := (r.apply_symm_apply x.1).symm.trans (congrArg r hc)
    have hx0 : 0 ≤ x.2.val := x.2.property.1
    have hy0 : 0 ≤ y.2.val := y.2.property
    exact ⟨hcircle,by linarith,by linarith⟩
  · rintro ⟨hc,ht,hu⟩
    apply Prod.ext
    · change r.symm x.1=y.1
      rw [hc,r.symm_apply_apply]
    · apply Subtype.ext
      change 1-x.2.val=1+y.2.val
      rw [ht,hu]
      ring

lemma boundary_physical_zero (r : LoopCircle ≃ₜ LoopCircle) (t : LoopCircle) :
    boundaryOuter r (r t,1) = (t,⟨0,by simp⟩) := by
  apply Prod.ext
  · exact r.symm_apply_apply _
  · apply Subtype.ext
    change 1-(1:ℝ)=0
    ring

end WP.V5.Stage1.TraceModels
