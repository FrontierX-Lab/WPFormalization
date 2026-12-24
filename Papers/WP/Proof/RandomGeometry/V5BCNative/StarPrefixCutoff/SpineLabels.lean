import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixCutoff.Truncation
import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.Stability

/-! Literal source labels at every observed spine vertex, retaining the
cut vertex strictly before the complete matched-prefix endpoint. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarPrefixCutoff
open Common VertexRoot FirstCut HeadBlob
open WP.V5.Brownian.BC.Geometry

lemma actual_spineRelativeLabel_eq (w : Spine 0) (k : ℕ) :
    spineRelativeLabel w k=trajectoryLabel w.val k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change spineRelativeLabel w k+stepLabelIncrement (w.val k)=trajectoryLabel w.val (k+1)
    rw [ih]
    simp only [trajectoryLabel,Finset.sum_range_succ]

lemma actual_spineVertex_label (w : Spine 0) (k : ℕ) :
    incomingLabel (.inr w) (spineVertex w k)=trajectoryLabel w.val k := by
  simp only [incomingLabel,spineVertex,addressVertex,Option.bind_some,trace_spinePath,
    Option.map_some,Option.getD_some]
  exact actual_spineRelativeLabel_eq w k

def observedRealSpineVertex (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T) (k : ℕ) (hk : k<h) :
    RealChildVertex (.inl t) :=
  ⟨(observedFiniteSpineVertex w t h T ht k hk).val,by
    intro he
    have ha := observedFiniteSpineVertex_address w t h T ht k hk
    rw [he] at ha
    cases ha⟩

lemma actual_observedReal_address (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T) (k : ℕ) (hk : k<h) :
    (observedRealSpineVertex w t h T ht k hk).val.val=some (spinePath w k) := rfl

lemma actual_observedReal_label (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T) (k : ℕ) (hk : k<h) :
    incomingLabel (.inl t) (observedRealSpineVertex w t h T ht k hk).val=trajectoryLabel w.val k := by
  have hh := (graftOutsideEquiv_data w t h T ht (observedFiniteSpineVertex w t h T ht k hk)).2
  have he : graftOutsideEquiv w t h T ht (observedFiniteSpineVertex w t h T ht k hk)=
      observedSpineVertex w h k hk := (graftOutsideEquiv w t h T ht).apply_symm_apply _
  rw [he] at hh
  exact hh.trans (actual_spineVertex_label w k)

end WP.V5.Brownian.BC.StarPrefixCutoff
