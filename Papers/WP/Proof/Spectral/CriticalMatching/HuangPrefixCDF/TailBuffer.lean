import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualExceptionalRealization
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.HuangPrefixCDF
open Set MeasureTheory Metric
open WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open scoped ENNReal _root_.Topology

/-- Only a tail bounded away from1 is finite. No false local finiteness of the
real zero-extension at the excluded boundary1 is asserted. -/
lemma aboveOne_tail_lt_top (μ:Measure AboveOne)[IsLocallyFiniteMeasure μ]
    (a:ℝ)(hsupport:μ {x | a<x.val}=0)(q:ℝ)(hq:1<q) :
    μ {x | q≤x.val}<⊤ := by
  let lo:AboveOne:=⟨q,hq⟩
  let hi:AboveOne:=⟨max a q,hq.trans_le (le_max_right _ _)⟩
  have hK:IsCompact (Icc lo hi):=by
    rw [Subtype.isCompact_iff]
    have him:(fun x:AboveOne=>x.val) '' Icc lo hi=Icc q (max a q):=by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x,hq.trans_le hx.1⟩,hx,rfl⟩
    rw [him]
    exact isCompact_Icc
  have hsub:{x:AboveOne | q≤x.val}⊆Icc lo hi∪{x:AboveOne | a<x.val}:=by
    intro x hx
    by_cases hxa:x.val≤a
    · exact Or.inl ⟨hx,hxa.trans (le_max_left _ _)⟩
    · exact Or.inr (lt_of_not_ge hxa)
  calc
    _ ≤ μ (Icc lo hi)+μ {x:AboveOne | a<x.val}:=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = μ (Icc lo hi):=by rw [hsupport,add_zero]
    _ < ⊤:=hK.measure_lt_top

/-- A regular supported actual exceptional measure has arbitrarily close
left threshold buffers. Atoms, including a possible atom at a, are allowed. -/
lemma aboveOne_tail_outer_buffer (μ:Measure AboveOne)[IsLocallyFiniteMeasure μ]
    [Measure.Regular μ](a:ℝ)(hsupport:μ {x | a<x.val}=0)
    (r:ℝ)(hr:1<r)(δ:ℝ)(hδ:0<δ) :
    ∃q:ℝ,1<q ∧ q<r ∧
      (μ {x:AboveOne | q≤x.val}).toReal≤(μ {x:AboveOne | r≤x.val}).toReal+δ := by
  let E:Set AboveOne:={x | r≤x.val}
  have hfinite:μ E≠⊤:=(aboveOne_tail_lt_top μ a hsupport r hr).ne
  obtain ⟨U,hEU,hU,hμU⟩:=E.exists_isOpen_lt_add hfinite
    (ENNReal.ofReal_pos.mpr hδ).ne'
  let z:AboveOne:=⟨r,hr⟩
  have hz:z∈U:=by
    apply hEU
    change r≤r
    exact le_rfl
  obtain ⟨e,he,hball⟩:=Metric.isOpen_iff.mp hU z hz
  let d:ℝ:=min (e/2) ((r-1)/2)
  have hd:0<d:=lt_min (by positivity) (by linarith)
  have hde:d<e:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdgap:d≤(r-1)/2:=min_le_right _ _
  let q:ℝ:=r-d
  have hq:1<q:=by dsimp only [q];linarith
  have hqr:q<r:=by dsimp only [q];linarith
  have hsub:{x:AboveOne | q≤x.val}⊆U:=by
    intro x hx
    by_cases hxr:r≤x.val
    · exact hEU hxr
    · apply hball
      change dist (x:ℝ) r<e
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hxr))]
      change r-d≤x.val at hx
      linarith
  have hm:μ {x:AboveOne | q≤x.val}≤μ E+ENNReal.ofReal δ:=
    (measure_mono hsub).trans hμU.le
  have hf:μ E+ENNReal.ofReal δ≠⊤:=ENNReal.add_ne_top.mpr ⟨hfinite,ENNReal.ofReal_ne_top⟩
  have hreal:=ENNReal.toReal_mono hf hm
  rw [ENNReal.toReal_add hfinite ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ.le] at hreal
  exact ⟨q,hq,hqr,hreal⟩

end WP.V5.Stage1.HuangPrefixCDF
