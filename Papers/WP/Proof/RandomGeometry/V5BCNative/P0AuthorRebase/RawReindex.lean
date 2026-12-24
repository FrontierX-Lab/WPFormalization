import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.AuthorRecipe
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CriticalDictionary

/-! OWN full angular-measure reindexing. No prior law is a premise and no
scalar degree-PMF surrogate replaces the actual root patch cells. -/
noncomputable section
open Classical
namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common P0RootProposal MeasureTheory Set VertexRoot
open scoped ENNReal

lemma redPatch_redBit (s : Shape) : redBit (redPatch s)=1 := rfl

lemma redPatch_blackPorts (s : Shape) : blackPorts (redPatch s)=s.numLeaves := by
  have h := blackPorts_redBit (redPatch s)
  rw [redPatch_redBit,VertexRoot.totalDegree,leafIndex_card] at h
  change blackPorts (redPatch s)+1=s.numLeaves+1 at h
  omega

def redPatchEquiv : Shape ≃ {p : PatchShape // RootPortRed p} where
  toFun s := ⟨redPatch s,rfl⟩
  invFun p := p.val.shape
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨s,r⟩,hp⟩
    change r=some (Sum.inl ()) at hp
    cases hp
    rfl

lemma measurable_shape_density (f : PatchShape → ℝ≥0∞) :
    Measurable (fun d : RootBlobSeed => f d.1) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun _ : Coordinates p.shape => f p)
  exact measurable_const

lemma rootPatch_shape_withDensity (f : PatchShape → ℝ≥0∞) :
    rootPatchMeasure.withDensity (fun d => f d.1) =
      Measure.sum (fun p : PatchShape =>
        (f p*patchWeight p) • (patchCellMeasure p).map (fun x => (⟨p,x⟩ : RootBlobSeed))) := by
  rw [rootPatchMeasure,withDensity_sum]
  apply congrArg Measure.sum
  funext p
  rw [withDensity_smul_measure,
    WP.V5.BC.withDensity_map_pullback _ _ (WP.V5.BC.measurable_sigma_inclusion p) _
      (measurable_shape_density f)]
  change patchWeight p • ((patchCellMeasure p).withDensity (fun _ => f p)).map _ = _
  rw [withDensity_const,Measure.map_smul _ (WP.V5.BC.measurable_sigma_inclusion p).aemeasurable,smul_smul]
  rw [mul_comm]

lemma mutantRootRaw_red_shape_sum : mutantRootRaw =
    Measure.sum (fun s : Shape =>
      ((s.numLeaves : ℝ≥0∞)*patchWeight (redPatch s)) • authorCell s) := by
  have hR : MeasurableSet {d : RootBlobSeed | RootPortRed d.1} := by
    apply measurableSet_setOfPred.mpr
    apply WP.V5.BC.measurable_sigma_sections
    intro p
    change Measurable (fun _ : Coordinates p.shape => RootPortRed p)
    exact measurable_const
  rw [mutantRootRaw,redRootPatchMeasure,←withDensity_indicator hR]
  change rootPatchMeasure.withDensity
    (fun d => if RootPortRed d.1 then (blackPorts d.1 : ℝ≥0∞) else 0) = _
  rw [rootPatch_shape_withDensity (fun p => if RootPortRed p then (blackPorts p : ℝ≥0∞) else 0)]
  ext A hA
  rw [Measure.sum_apply _ hA,Measure.sum_apply _ hA]
  simp only [Measure.smul_apply,smul_eq_mul]
  let f : PatchShape → ℝ≥0∞ := fun p =>
    (blackPorts p : ℝ≥0∞)*patchWeight p*
      ((patchCellMeasure p).map (fun x => (⟨p,x⟩ : RootBlobSeed))) A
  have he : (∑' p : PatchShape,
      ((if RootPortRed p then (blackPorts p : ℝ≥0∞) else 0)*patchWeight p)*
      ((patchCellMeasure p).map (fun x => (⟨p,x⟩ : RootBlobSeed))) A) =
      ∑' p : {p : PatchShape // RootPortRed p},f p.val := by
    trans ∑' p : PatchShape,({p : PatchShape | RootPortRed p} : Set PatchShape).indicator f p
    · apply tsum_congr
      intro p
      by_cases hp : RootPortRed p
      · rw [ite_eq_left hp,Set.indicator_of_mem (s := {r : PatchShape | RootPortRed r}) (a := p) hp]
      · rw [ite_eq_right hp,Set.indicator_of_notMem (s := {r : PatchShape | RootPortRed r}) (a := p) hp,zero_mul,zero_mul]
    · exact (tsum_subtype {p : PatchShape | RootPortRed p} f).symm

  rw [he,←redPatchEquiv.tsum_eq]
  apply tsum_congr
  intro s
  change (blackPorts (redPatch s) : ℝ≥0∞)*patchWeight (redPatch s)*authorCell s A = _
  rw [redPatch_blackPorts]

lemma ordinaryQ_pos : 0 < ordinaryQ :=
  CoefficientRoot.criticalF_native_pos (Real.pi/2) ⟨by positivity,by linarith [Real.pi_pos]⟩

def angularFactor : ℝ≥0∞ := ENNReal.ofReal (xiCrit/ordinaryQ^2)

lemma angularFactor_pos : 0 < angularFactor :=
  ENNReal.ofReal_pos.mpr (div_pos CoefficientRoot.criticalXi_native_pos (sq_pos_of_pos ordinaryQ_pos))

lemma angularFactor_ne_top : angularFactor≠∞ := ENNReal.ofReal_ne_top

lemma patchWeight_red_factor (s : Shape) :
    patchWeight (redPatch s)=angularFactor*ENNReal.ofReal (ordinaryQ^s.numLeaves) := by
  have hq : ordinaryQ≠0 := ordinaryQ_pos.ne'
  have hr : xiCrit*ordinaryQ^((s.numLeaves:ℤ)-2)=
      (xiCrit/ordinaryQ^2)*ordinaryQ^s.numLeaves := by
    rw [zpow_sub₀ hq,zpow_natCast]
    simp only [zpow_ofNat]
    ring
  rw [patchWeight,redPatch_redBit,redPatch_blackPorts,pow_one,hr,
    ENNReal.ofReal_mul (div_nonneg CoefficientRoot.criticalXi_native_pos.le (sq_nonneg ordinaryQ))]
  rfl

/-- Exact OWN full-measure dictionary. It retains every actual angular
fibre, not just degree atoms; the only factor is K-independent xi/q². -/
theorem mutantRootRaw_eq_author_scaled : mutantRootRaw=angularFactor • authorRootRaw := by
  rw [mutantRootRaw_red_shape_sum,authorRootRaw]
  ext A hA
  rw [Measure.sum_apply _ hA,Measure.smul_apply,Measure.sum_apply _ hA,smul_eq_mul,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,patchWeight_red_factor]
  ac_rfl

end WP.V5.Brownian.BC.P0AuthorRebase
