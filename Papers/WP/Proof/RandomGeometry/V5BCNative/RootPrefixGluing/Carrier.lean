import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedChildTipExtension.ActualConditional
import Papers.WP.Proof.RandomGeometry.V5BCNative.RawRootDecorationTV.ResidualExpectation

/-! The ACTUAL two root coordinates, finite marked-child and infinite full
Source coordinates used in the current-paper root/prefix gluing. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGluing
open Common VertexRoot StarFactor ResidualChildPrefixKernel WholePrefixCoupling
open RawRootDecorationTV MeasureTheory ProbabilityTheory Set

abbrev RootPair := CompleteWithCemetery × CompleteWithCemetery
abbrev SmallFinite := CompleteWithCemetery × MarkedCemetery
abbrev InfiniteRootSource := CompleteWithCemetery × Spine halfType.val
abbrev SmallJoined := SmallFinite × InfiniteRootSource

def shuffle : RootPair × (MarkedCemetery × Spine halfType.val) → SmallJoined :=
  fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))

theorem measurable_shuffle : Measurable shuffle :=
  ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

def combinedMismatch (h : ℕ) : Set SmallJoined :=
  {p | p.1.1≠p.2.1 ∨ taggedPrefix h p.1.2≠sourcePrefix halfType h p.2.2}

theorem measurableSet_combinedMismatch (h : ℕ) : MeasurableSet (combinedMismatch h) :=
  ((measurableSet_eq_fun (measurable_fst.comp measurable_fst)
    (measurable_fst.comp measurable_snd)).compl).union
  ((measurableSet_eq_fun ((measurable_taggedPrefix h).comp (measurable_snd.comp measurable_fst))
    ((measurable_sourcePrefix halfType h).comp (measurable_snd.comp measurable_snd))).compl)

def rootCost (n h : ℕ) : CompleteWithCemetery → ℝ :=
  Sum.elim (fun _ => 1) (fun C => residualPrefixCost halfType (fun _ => h) n (completeSideMass C))

theorem measurable_rootCost (n h : ℕ) : Measurable (rootCost n h) :=
  measurable_const.sumElim (measurable_residualPrefixCost halfType (fun _ => h) n)

theorem rootCost_unit_bounds (n h : ℕ) (q : CompleteWithCemetery) :
    0≤rootCost n h q ∧ rootCost n h q≤1 := by
  cases q with
  | inl _ => exact ⟨zero_le_one,le_rfl⟩
  | inr C => exact residualPrefixCost_unit_bounds halfType (fun _ => h) n (completeSideMass C)

end WP.V5.Brownian.BC.RootPrefixGluing
