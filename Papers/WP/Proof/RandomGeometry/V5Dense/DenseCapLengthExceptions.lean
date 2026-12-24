import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkedBadMean

/-! A length-null exception can be rejected in the joint Borel cap
screen, and no actual source cap lies in it almost surely. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

open Set MeasureTheory Filter
open scoped Classical ENNReal UpperHalfPlane MatrixGroups
universe u v w

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W₀ : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W₀)
  {n : ℕ} (D : MulticurveCutData n 1)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

private theorem measurable_cut_waist :
    Measurable (fun t : CutModuli (W0:=W₀) (D:=D) Slices st => t.1) := by
  apply measurable_comap_iff.mpr
  exact measurable_fst.comp (comap_measurable (cutModuliToTotal W₀ Slices D st))

/-- Mark all length fibres in a Borel null superset of the exceptions.
A retained piece has the good length pointwise, even when the positive
chart is given only a.e. The integrated physical screen is unchanged. -/
theorem exists_borel_screen_rejecting_null_waists (W : ℝ)
    (Good : PositiveLengths 1 → Prop) (hGood : ∀ᵐ x ∂positiveWaistWindowMeasure W, Good x)
    (c : Fin D.components)
    (E : ∀ x : PositiveLengths 1,
      Set (G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)))
    (hm : Measurable (badCutChildTest Slices D st c E))
    (hi : InvariantObservable W₀ Slices D st (badCutChildTest Slices D st c E)) :
    ∃ E' : ∀ x : PositiveLengths 1,
      Set (G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)),
      Measurable (badCutChildTest Slices D st c E') ∧
      InvariantObservable W₀ Slices D st (badCutChildTest Slices D st c E') ∧
      (∀ x, E x ⊆ E' x) ∧
      (∀ x, ¬Good x → E' x = univ) ∧
      (∀ᵐ x ∂positiveWaistWindowMeasure W, E' x = E x) := by
  let μ := positiveWaistWindowMeasure W
  let B := toMeasurable μ {x | ¬Good x}
  have hB : MeasurableSet B := measurableSet_toMeasurable μ _
  have hNull : μ B = 0 := (measure_toMeasurable _).trans (ae_iff.mp hGood)
  let E' := fun x => if x ∈ B then univ else E x
  let Ω := {t : CutModuli (W0:=W₀) (D:=D) Slices st | t.1 ∈ B}
  have hOmega : MeasurableSet Ω := measurable_cut_waist Slices D st hB
  have hTest : badCutChildTest Slices D st c E' =
      Ω.piecewise (fun _ => (1:ℝ≥0∞)) (badCutChildTest Slices D st c E) := by
    funext t
    by_cases ht : t.1 ∈ B
    · simp [badCutChildTest,E',Ω,ht,piecewise]
    · simp [badCutChildTest,E',Ω,ht,piecewise]
  refine ⟨E',hTest ▸ measurable_const.piecewise hOmega hm,?_,?_,?_,?_⟩
  · intro t u h
    have hx : t.1 = u.1 := Subtype.ext h.1
    rw [hTest]
    by_cases ht : t.1 ∈ B
    · have hu : u.1 ∈ B := hx ▸ ht
      simp [Ω,piecewise,ht,hu]
    · have hu : u.1 ∉ B := hx ▸ ht
      simpa [Ω,piecewise,ht,hu] using hi t u h
  · intro x
    by_cases hx : x ∈ B
    · exact fun _ _ => by simp [E',hx]
    · exact fun _ hz => by simpa [E',hx] using hz
  · intro x hx
    exact ite_eq_left (subset_toMeasurable μ _ hx)
  · have hOut : ∀ᵐ x ∂μ, x ∉ B := by rwa [ae_iff,show {x | ¬ (x ∉ B)} = B by simp]
    filter_upwards [hOut] with x hx
    exact ite_eq_right hx

include Slices st in
/-- An almost-everywhere property of the actual positive waist length is
true simultaneously for every original native cut in this descriptor
and window, on almost every WP surface. -/
theorem original_one_cut_all_waists_ae_of_length_ae
    {g : ℕ} (hg : WP.Stable g n) (W : ℝ)
    (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c,D.genus c)+1+1=g+D.components)
    (Good : PositiveLengths 1 → Prop) (hGood : ∀ᵐ x ∂positiveWaistWindowMeasure W, Good x) :
    ∀ᵐ X ∂wpProbability G g n, ∀ p : ActualPoint A hc β D W, p.1 = X →
      Good (actualLengths A hc β D W p) := by
  let μ := positiveWaistWindowMeasure W
  let B := toMeasurable μ {x | ¬Good x}
  have hB : MeasurableSet B := measurableSet_toMeasurable μ _
  have hNull : μ B = 0 := (measure_toMeasurable _).trans (ae_iff.mp hGood)
  let Ψ (t : CutModuli (W0:=W₀) (D:=D) Slices st) : ℝ≥0∞ := B.indicator (fun _ => 1) t.1
  have hMeas : Measurable Ψ :=
    (measurable_const.indicator hB).comp (measurable_cut_waist Slices D st)
  have hInv : InvariantObservable W₀ Slices D st Ψ := fun _ _ h =>
    congrArg (B.indicator (fun _ => (1:ℝ≥0∞))) (Subtype.ext h.1)
  obtain ⟨F,_,hLaw⟩ := WP.V5.ReindexedCut.actual_genuine_child_integration
    A hc W₀ Slices D W β st hg hLabels h11 h20 hConnected hEuler
  obtain ⟨hCount,_,hIntegral⟩ := hLaw Ψ hMeas hInv
  have hZero :
      (∫⁻ X, trueShapeSum A hc β D W W₀ Slices st F Ψ X ∂G.wpMeasure g n (fun _ => 0)) = 0 := by
    rw [hIntegral]
    have hIntZero :
        (∫⁻ x : PositiveLengths 1,
           (∫⁻ Y : PieceTuple (G:=G) D x.val, Ψ ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) *
             ∏ e, ENNReal.ofReal (x.val e) ∂μ) = 0 := by
      rw [←lintegral_zero (μ:=μ)]
      apply lintegral_congr_ae
      have hOut : ∀ᵐ x ∂μ, x ∉ B := by rwa [ae_iff, show {x | ¬(x ∉ B)} = B by simp]
      filter_upwards [hOut] with x hx
      simp [Ψ,indicator_of_notMem hx]
    change _ * (∫⁻ x : PositiveLengths 1, _ ∂μ) = 0
    rw [hIntZero,mul_zero]
  have hZeroAE := (lintegral_eq_zero_iff hCount).mp hZero
  unfold wpProbability
  apply Measure.ae_smul_measure
  filter_upwards [hZeroAE] with X hX
  intro p hp
  subst X
  unfold trueShapeSum at hX
  have hσ := ENNReal.tsum_eq_zero.mp hX p.2.val
  rw [dite_eq_left p.2.property] at hσ
  by_contra hn
  have hMem : actualLengths A hc β D W p ∈ B :=
    subset_toMeasurable μ _ hn
  simp [Ψ,decode,indicator_of_mem hMem] at hσ

end WP.V5.DenseCapCount
