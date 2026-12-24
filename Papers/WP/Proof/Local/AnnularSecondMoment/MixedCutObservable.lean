import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Observable
import Papers.WP.Proof.Combinatorics.ProfileAggregate.MixedEdgeWindow

/-! A genuine cut remembers one full nonannular rooted component and one
ordered marked actual waist edge. Both physical factors are invariant
under exactly the original labelled cut relabelling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.ActualSupportFunctor

variable {n r : ℕ}

/-- The marked physical waist is outside the chosen core. Every other edge
is a boundary slot of that core. Loops at the carrier are retained. -/
def cutEdgeMeetsCarrier (D : MulticurveCutData n r) (v : Fin D.components) (e : Fin r) : Prop :=
  ∃ i : Fin 2, D.edgeVertex (e,i) = v

/-- The genuine mixed nonleading cut criterion. The carrier cap is the
original root-cap condition and the marked edge is an actual cut edge. -/
def MixedNonleadingEligible (D : MulticurveCutData n r) (M : ℕ)
    (v : Fin D.components) (e : Fin r) : Prop :=
  2*D.genus v+D.boundaryCount v ≤ M+2 ∧
    ¬cutEdgeMeetsCarrier D v e ∧ (∀ f, f ≠ e → cutEdgeMeetsCarrier D v f) ∧
    ¬cutAllocationLeadingWithOffset D {v} 0

private theorem cutEdgeMeetsCarrier_isomorphism {D E : MulticurveCutData n r}
    (a : D.Isomorphism E) (v : Fin D.components) (e : Fin r) :
    cutEdgeMeetsCarrier D v e ↔ cutEdgeMeetsCarrier E (a.vertexEquiv v) e := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨if a.flip e then i.rev else i,(a.edge_eq e i).symm.trans (congrArg a.vertexEquiv hi)⟩
  · rintro ⟨i,hi⟩
    have hh := (a.symm.edge_eq e i).symm.trans (congrArg a.vertexEquiv.symm hi)
    exact ⟨if a.symm.flip e then i.rev else i,by simpa only [Equiv.symm_apply_apply] using hh⟩

theorem mixedNonleadingEligible_isomorphism {D E : MulticurveCutData n r}
    (a : D.Isomorphism E) (M : ℕ) (v : Fin D.components) (e : Fin r) :
    MixedNonleadingEligible D M v e ↔ MixedNonleadingEligible E M (a.vertexEquiv v) e := by
  have hcap : 2*D.genus v+D.boundaryCount v ≤ M+2 ↔
      2*E.genus (a.vertexEquiv v)+E.boundaryCount (a.vertexEquiv v) ≤ M+2 := by
    rw [a.genus_eq,← a.boundaryCount_eq]
  have hlead : cutAllocationLeadingWithOffset D {v} 0 ↔
      cutAllocationLeadingWithOffset E {a.vertexEquiv v} 0 := by
    simpa only [Finset.map_singleton,Equiv.toEmbedding_apply] using
      cutAllocationLeadingWithOffset_isomorphism a {v} 0
  unfold MixedNonleadingEligible
  refine and_congr hcap (and_congr (not_congr (cutEdgeMeetsCarrier_isomorphism a v e)) (and_congr ?_ (not_congr hlead)))
  exact forall_congr' fun f => ⟨fun h hf => (cutEdgeMeetsCarrier_isomorphism a v f).mp (h hf),
    fun h hf => (cutEdgeMeetsCarrier_isomorphism a v f).mpr (h hf)⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (D : MulticurveCutData n r) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- Actual rooted nonannular component factor and actual marked waist
length weight. The marked edge variable is shared with the original
positive-length integration. -/
def mixedCutObservable (M : ℕ) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞)
    (t : CutModuli (W0:=W0) (D:=D) S0 st) : ℝ≥0∞ :=
  ∑ p : Fin D.components × Fin r,
    if MixedNonleadingEligible D M p.1 p.2 then
      componentFibre W0 S0 D st R j f hf p.1 t * q (t.1.val p.2) else 0

theorem measurable_mixedCutObservable (M : ℕ) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞) (hq : Measurable q) :
    Measurable (mixedCutObservable W0 S0 D st M R j f hf q) := by
  have hTot : Measurable (cutModuliToTotal W0 S0 D st) := measurable_iff_comap_le.mpr le_rfl
  apply Finset.measurable_sum
  intro p _
  by_cases hp : MixedNonleadingEligible D M p.1 p.2
  · simp only [hp,ite_true]
    exact (measurable_componentFibre W0 S0 D st R j f hf p.1).mul
      (hq.comp ((measurable_pi_apply p.2).comp hTot.fst))
  · simp only [hp,ite_false]
    exact measurable_const

theorem mixedCutObservable_invariant (M : ℕ) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞) :
    InvariantObservable W0 S0 D st (mixedCutObservable W0 S0 D st M R j f hf q) := by
  intro t u htu
  obtain ⟨hLength,a,ha⟩ := htu
  have hc (c : Fin D.components) :
      componentFibre W0 S0 D st R j f hf c t =
        componentFibre W0 S0 D st R j f hf (a.vertexEquiv c) u := by
    obtain ⟨rho,sigma,b,hrho,hsigma,hb,_hperipheral⟩ := ha c
    rw [componentFibre_of_representedBy W0 S0 D st R j f hf c t rho hrho,
      componentFibre_of_representedBy W0 S0 D st R j f hf (a.vertexEquiv c) u sigma hsigma]
    exact actualFibre_conjugacy R j f hf _ _ b hb
  let m : (Fin D.components × Fin r) ≃ (Fin D.components × Fin r) :=
    Equiv.prodCongr a.vertexEquiv (Equiv.refl _)
  unfold mixedCutObservable
  apply Fintype.sum_equiv m
  intro p
  change (if MixedNonleadingEligible D M p.1 p.2 then _ else 0) =
    if MixedNonleadingEligible D M (a.vertexEquiv p.1) p.2 then _ else 0
  have he := mixedNonleadingEligible_isomorphism a M p.1 p.2
  by_cases hp : MixedNonleadingEligible D M p.1 p.2
  · rw [ite_eq_left hp,ite_eq_left (he.mp hp),hc p.1,hLength]
    rfl
  · rw [ite_eq_right hp,ite_eq_right (fun h => hp (he.mpr h))]

end WP.V5.Stage1.MixedCarrierWaist
