import Papers.WP.Proof.Local.AnnularSecondMoment.MixedLeadingWindows
import Papers.WP.Proof.Local.AnnularSecondMoment.MixedLeadingMean

/-! Exact finite-genus WP length disintegration of the original leading
marked-waist/nonannular-carrier pairs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7500000

universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Stage1.OrderedPairCut WP.V5.OuterSigned WP.V5.RawFibre
open WP.Geometry.HyperbolicModel FiniteCut WP.Geometry.HyperbolicCusps

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- On the actual cut moduli, the marked waist keeps its single physical
length and the nonannular factor uses its original true closed-fibre integral. -/
def leadingMixedCutObservable (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞)
    (t : CutModuli (W0:=W0) (D:=D) S0 st) : ℝ≥0∞ :=
  ∑ p : Fin D.components × Fin r,
    if MixedLeadingEligible D (rootCap R j) p.1 p.2 then
      componentFibre W0 S0 D st R j f hf p.1 t * (Iic L).indicator q (t.1.val p.2) else 0

theorem measurable_leadingMixedCutObservable (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞) (hq : Measurable q) :
    Measurable (leadingMixedCutObservable W0 S0 D st R L j f hf q) := by
  have hTot : Measurable (cutModuliToTotal W0 S0 D st) := measurable_iff_comap_le.mpr le_rfl
  apply Finset.measurable_sum
  intro p _
  by_cases hp : MixedLeadingEligible D (rootCap R j) p.1 p.2
  · have hL : Measurable (fun t : CutModuli (W0:=W0) (D:=D) S0 st => t.1.val p.2) :=
      (measurable_pi_apply p.2).comp hTot.fst
    simp only [hp,ite_true]
    exact (measurable_componentFibre W0 S0 D st R j f hf p.1).mul
      ((hq.indicator measurableSet_Iic).comp hL)
  · simp only [hp,ite_false]
    exact measurable_const

theorem leadingMixedCutObservable_invariant (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞) :
    InvariantObservable W0 S0 D st (leadingMixedCutObservable W0 S0 D st R L j f hf q) := by
  intro t u htu
  obtain ⟨hLength,a,ha⟩ := htu
  have hc (c : Fin D.components) : componentFibre W0 S0 D st R j f hf c t =
      componentFibre W0 S0 D st R j f hf (a.vertexEquiv c) u := by
    obtain ⟨rho,sigma,b,hrho,hsigma,hb,_⟩ := ha c
    rw [componentFibre_of_representedBy W0 S0 D st R j f hf c t rho hrho,
      componentFibre_of_representedBy W0 S0 D st R j f hf (a.vertexEquiv c) u sigma hsigma]
    exact actualFibre_conjugacy R j f hf _ _ b hb
  let m : (Fin D.components × Fin r) ≃ (Fin D.components × Fin r) :=
    Equiv.prodCongr a.vertexEquiv (Equiv.refl _)
  unfold leadingMixedCutObservable
  apply Fintype.sum_equiv m
  intro p
  change (if MixedLeadingEligible D (rootCap R j) p.1 p.2 then _ else 0) =
    if MixedLeadingEligible D (rootCap R j) (a.vertexEquiv p.1) p.2 then _ else 0
  have he := mixedLeadingEligible_isomorphism a (rootCap R j) p.1 p.2
  by_cases hp : MixedLeadingEligible D (rootCap R j) p.1 p.2
  · rw [ite_eq_left hp,ite_eq_left (he.mp hp),hc p.1,hLength]
    rfl
  · rw [ite_eq_right hp,ite_eq_right (fun h => hp (he.mpr h))]

section Classified

variable (A) (hcA) {g : ℕ} (W : ℝ) (hs : WP.Stable g n)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)

def leadingMixedClassifiedWindowSum (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑' σ : Window (A.model g n X) r W,
    if Nonempty ((descriptor (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface) (β X) σ).Isomorphism D) then
      leadingMixedWindowSum (A.model g n X) (hcA g n X) (SB.regularity g n hs X)
        (chosenSourceLift (A.model g n X).surface) (β X) σ R L j f q else 0

private theorem leadingMixedCutObservable_eq_window
    (F : ∀ p : ActualPoint A hcA β D W, PieceTuple (G:=G) D (actualLengths A hcA β D W p).val)
    (hF : PointwiseReindexedFamily A hcA β D W W0 S0 st F)
    (p : ActualPoint A hcA β D W)
    (R L : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞) :
    leadingMixedCutObservable W0 S0 D st R L j f hf q (decode A hcA β D W W0 S0 st F p) =
      leadingMixedWindowSum (A.model g n p.1) (hcA g n p.1) (SB.regularity g n hs p.1)
        (chosenSourceLift (A.model g n p.1).surface) (β p.1) p.2.val R L j f q := by
  obtain ⟨a,hIdent⟩ := hF p
  let e : (Fin (actualDescriptor A hcA β D W p).components × Fin r) ≃
      (Fin D.components × Fin r) := Equiv.prodCongr a.vertexEquiv (Equiv.refl _)
  unfold leadingMixedCutObservable leadingMixedWindowSum leadingWindowRootWeight
  symm
  apply Fintype.sum_equiv e
  intro roots
  let c := roots.1
  let w := roots.2
  let Lw := (A.model g n p.1).curves.length (p.2.val.val w)
  change (if MixedLeadingEligible (actualDescriptor A hcA β D W p) (rootCap R j) c w ∧
    Lw ≤ L then _ else 0) =
      if MixedLeadingEligible D (rootCap R j) (a.vertexEquiv c) w then _ else 0
  have he := mixedLeadingEligible_isomorphism a (rootCap R j) c w
  by_cases hE : MixedLeadingEligible (actualDescriptor A hcA β D W p) (rootCap R j) c w
  · rw [ite_eq_left (he.mp hE)]
    have hL : ((decode A hcA β D W W0 S0 st F p).1.val w) = Lw := rfl
    change (if _ ∧ Lw ≤ L then _ else 0) =
      componentFibre W0 S0 D st R j f hf (a.vertexEquiv c) (decode A hcA β D W W0 S0 st F p) *
        (Iic L).indicator q ((decode A hcA β D W W0 S0 st F p).1.val w)
    rw [hL]
    by_cases hB : Lw ≤ L
    · rw [ite_eq_left ⟨hE,hB⟩,indicator_of_mem (show Lw ∈ Iic L from hB)]
      have hfib := componentFibre_eq_actual_component A hcA W0 S0 D W β st hs p a (F p)
        c (hIdent c) R j f hf
      exact congrArg₂ (fun x y : ℝ≥0∞ => x*y) hfib.symm rfl
    · rw [ite_eq_right (fun h => hB h.2),indicator_of_notMem (show Lw ∉ Iic L from hB),mul_zero]
  · exact (ite_eq_right (fun h => hE h.1)).trans (ite_eq_right (fun h => hE (he.mpr h))).symm

/-- This is the genuine original leading marked-cut WP integral on one
cut type, with one twist factor for the marked edge. -/
theorem leadingMixedClassifiedWindowSum_wp_formula
    (hLabels : SourceLabelsAgree A hcA β W0 hs)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c,D.genus c)+r+1=g+D.components)
    (R L : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (q : ℝ → ℝ≥0∞) (hq : Measurable q) :
    Measurable (leadingMixedClassifiedWindowSum (SB:=SB) A hcA D W hs β R L j f q) ∧
      Measurable (fun x : PositiveLengths r => ∫⁻Y : PieceTuple (G:=G) D x.val,
        leadingMixedCutObservable W0 S0 D st R L j f hf q ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) ∧
      (∫⁻ X, leadingMixedClassifiedWindowSum (SB:=SB) A hcA D W hs β R L j f q X
        ∂G.wpMeasure g n (fun _ => 0)) =
        (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹*
          ∫⁻ x : PositiveLengths r in {x | ∀ e,x.val e ≤ W},
            (∫⁻Y : PieceTuple (G:=G) D x.val,
              leadingMixedCutObservable W0 S0 D st R L j f hf q ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) *
              ∏ e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  obtain ⟨F,hF,hLaw⟩ := WP.V5.ReindexedCut.actual_genuine_child_integration
    A hcA W0 S0 D W β st hs hLabels h11 h20 hConnected hEuler
  have hExact : trueShapeSum A hcA β D W W0 S0 st F
      (leadingMixedCutObservable W0 S0 D st R L j f hf q) =
      leadingMixedClassifiedWindowSum (SB:=SB) A hcA D W hs β R L j f q := by
    funext X
    unfold trueShapeSum leadingMixedClassifiedWindowSum
    apply tsum_congr
    intro σ
    split_ifs with hσ
    · exact leadingMixedCutObservable_eq_window (A:=A) (hcA:=hcA) W0 S0 D st W hs β F hF ⟨X,σ,hσ⟩ R L j f hf q
    · rfl
  have hResult := hLaw _ (measurable_leadingMixedCutObservable W0 S0 D st R L j f hf q hq)
    (leadingMixedCutObservable_invariant W0 S0 D st R L j f hf q)
  rw [hExact] at hResult
  exact hResult

end Classified


section Original

variable (A) (hcA) (T : MulticurveTopology.{u,v,w,z} G H)
  {g : ℕ} (hs : WP.Stable g n)

include S0 in
/-- Exact WP formula for the original leading physical mixed catalogue.
The edge factorial counts only the orderings of the actual cut set.
Each ordered descriptor retains its own orientation coefficient and
its original physical twist Jacobian. -/
theorem original_mixed_leading_wp_formula
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (R L : ℝ) (hR : 0 ≤ R) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞) (hq : Measurable q) :
    let W := max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) L
    let M := originalPhysicalMixedLeadingExteriorSum A hcA W0 hs R L j f q
    Measurable M ∧
      (∫⁻ X, M X ∂wpProbability G g n) =
        (G.wpMeasure g n (fun _ => 0) univ)⁻¹ *
          ∑ r ∈ Finset.range (rootCap R j+4),(r.factorial : ℝ≥0∞)⁻¹ *
            ∑ o : T.Orbit g n r,((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹*
              ∫⁻ x : PositiveLengths r in {x | ∀ e,x.val e ≤ W},
                (∫⁻ Y : PieceTuple (G:=G) (T.cut o) x.val,
                  leadingMixedCutObservable W0 S0 (T.cut o) (T.cut_stable o) R L j f hf q ⟨x,Y⟩
                    ∂pieceWP (G:=G) (T.cut o) x.val) *
                ∏ e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  intro W M
  let β := sourceCuspEquiv W0 g n hs
  let C (k : ℕ) (o : T.Orbit g n k) :=
    leadingMixedClassifiedWindowSum (SB:=SB) A hcA (T.cut o) W hs β R L j f q
  have hLaw (k : ℕ) (o : T.Orbit g n k) := leadingMixedClassifiedWindowSum_wp_formula (A:=A) (hcA:=hcA) W0 S0
    (T.cut o) (T.cut_stable o) W hs β (sourceCuspEquiv_labels W0 g n hs)
    h11 h20 (T.cut_connected o) (T.cut_euler o) R L j f hf q hq
  have hC (k : ℕ) (o : T.Orbit g n k) : Measurable (C k o) := (hLaw k o).1
  have he : M = fun X => ∑ k ∈ Finset.range (rootCap R j+4),
      (k.factorial : ℝ≥0∞)⁻¹ * ∑ o : T.Orbit g n k,C k o X := by
    funext X
    let B := A.model g n X
    let l := chosenSourceLift B.surface
    change physicalMixedLeadingExteriorSum B (hcA g n X) (SB.regularity g n hs X) l
        (β X) (FinitePrimitive.originalSupportingPieces B (hcA g n X) l) R L j f q = _
    rw [original_mixed_leading_finite_window_expansion B (hcA g n X) (SB.regularity g n hs X) l
      (β X) (FinitePrimitive.originalSupportingPieces B (hcA g n X) l) R L hR j f hf q]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    exact actual_window_catalogue_partition A T hcA X (β X)
      (fun σ => leadingMixedWindowSum B (hcA g n X) (SB.regularity g n hs X) l (β X) σ R L j f q)
  have hRow (k : ℕ) : Measurable (fun X => ∑ o : T.Orbit g n k,C k o X) :=
    Finset.measurable_sum _ (fun o _ => hC k o)
  refine ⟨he ▸ Finset.measurable_sum _ (fun k _ => (hRow k).const_mul _),?_⟩
  rw [wpProbability,lintegral_smul_measure]
  congr 1
  rw [he,lintegral_finsetSum _ (fun k _ => (hRow k).const_mul _)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [lintegral_const_mul _ (hRow k),lintegral_finsetSum _ (fun o _ => hC k o)]
  congr 1
  apply Finset.sum_congr rfl
  intro o hO
  exact (hLaw k o).2.2

end Original

end WP.V5.Stage1.MixedCarrierWaist
