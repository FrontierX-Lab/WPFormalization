import Papers.WP.Proof.Local.PositiveGenusWindow.Patterns

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace WP.V5.Local.PositiveGenusWindow
open WP.External WP.Critical WP.RandomGeometry WP.V5.Local
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading
open WP.V5.Local.ParabolicMean

/-- A finite list of ACTUAL original source slot patterns and root genus/cusp
types. It contains all labels with each of k,h,a<=M; no carrier selection or
geometric result is stored in an index. -/
abbrev BoundedPatternIndex (M : ℕ) :=
  Σk : Fin (M+1),Fin (M+1)×Fin (M+1)×SlotPattern k.val

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

/-- Literal ordered rooted-cut statistic, with the true positive-genus and
stability filters. Outside genera and original cusp labels remain complete. -/
def positivePatternTerm (T : MulticurveTopology.{u,v,w,z} G H) (M : ℕ) (L0 : ℝ)
    (i : BoundedPatternIndex M) {g n : ℕ} (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  if 0 < i.2.1.val then
    if Stable i.2.1.val (i.2.2.1.val+i.1.val) then
      patternBoxCount T i.2.2.2 i.2.1.val i.2.2.1.val L0 X
    else 0
  else 0

def allPositiveGenusBoxCount (T : MulticurveTopology.{u,v,w,z} G H)
    (M : ℕ) (L0 : ℝ) {g n : ℕ} (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑i : BoundedPatternIndex M,positivePatternTerm T M L0 i X

theorem measurable_positivePatternTerm (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) (M : ℕ) (L0 : ℝ)
    (i : BoundedPatternIndex M) (g n : ℕ) :
    Measurable (positivePatternTerm T M L0 i (g:=g) (n:=n)) := by
  unfold positivePatternTerm
  split_ifs
  · exact measurable_patternBoxCount T MI _ _ _ _ _ _
  · exact measurable_const
  · exact measurable_const

theorem measurable_allPositiveGenusBoxCount (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) (M : ℕ) (L0 : ℝ) (g n : ℕ) :
    Measurable (allPositiveGenusBoxCount T M L0 (g:=g) (n:=n)) :=
  Finset.measurable_sum _ (fun i _=>measurable_positivePatternTerm T MI M L0 i g n)

/-- The COMPLETE finite bounded list of original positive-genus rooted cut
counts has vanishing actual-area-normalized WP expectation. This is a genuine
statistical producer; no rare-screen/event domination is assumed or claimed. -/
theorem actual_all_positive_genus_box_count_mean_zero
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (M : ℕ) (L0 : ℝ) (hL0 : 0≤L0) (gs ns : ℕ→ℕ)
    (hs : ∀m,Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun m=>ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
      ∫⁻X,allPositiveGenusBoxCount T M L0 X ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0) := by
  have hi (i : BoundedPatternIndex M) :
      Tendsto (fun m=>ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
        ∫⁻X,positivePatternTerm T M L0 i X ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0) := by
    by_cases hpos : 0 < i.2.1.val
    · by_cases hst : Stable i.2.1.val (i.2.2.1.val+i.1.val)
      · simpa only [positivePatternTerm,ite_eq_left hpos,ite_eq_left hst] using
          positive_pattern_normalized_count_tendsto T MI i.2.2.2 i.2.1.val i.2.2.1.val
            hpos hst L0 hL0 gs ns hs hg lam hlam hd
      · simp only [positivePatternTerm,ite_eq_left hpos,ite_eq_right hst,lintegral_zero,mul_zero]
        exact tendsto_const_nhds
    · simp only [positivePatternTerm,ite_eq_right hpos,lintegral_zero,mul_zero]
      exact tendsto_const_nhds
  have ht:=tendsto_finsetSum (Finset.univ : Finset (BoundedPatternIndex M)) (fun i _=>hi i)
  simp only [Finset.sum_const_zero] at ht
  convert ht using 1
  funext m
  change ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
      (∫⁻X,∑i : BoundedPatternIndex M,positivePatternTerm T M L0 i X ∂wpProbability G (gs m) (ns m))=
    ∑i : BoundedPatternIndex M,ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
      ∫⁻X,positivePatternTerm T M L0 i X ∂wpProbability G (gs m) (ns m)
  rw [lintegral_finsetSum _ (fun i _=>measurable_positivePatternTerm T MI M L0 i (gs m) (ns m)),
    Finset.mul_sum]

end WP.V5.Local.PositiveGenusWindow
