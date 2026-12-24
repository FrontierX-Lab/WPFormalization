import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderOrbitCount
import Papers.WP.Proof.Local.BorderedSource.NativeFamily

/-! Explicit classical fixed-positive-boundary source for (K.11).
Mirzakhani (Invent. Math. 167, 2007), Theorems 2.1 and 7.1,
Lemma 7.2 and (7.5), or the author's original manuscript §8,
Theorem 8.1, Lemmas 8.2–8.4 and (8.3). The assumptions are geometric
marked Fenchel–Nielsen gluing, the full-orbifold Campbell product and
bordered unfolding for the actual ordered interior orbit observable.
There is no assumed bad-event bound or paper-specific source estimate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Critical.DisjointPants
open scoped Classical BigOperators ENNReal UpperHalfPlane MatrixGroups

abbrev PositiveOldLengths (k : ℕ) := {s : Fin k → ℝ // ∀ i, 0 < s i}

def markedTwistBox {k : ℕ} (s : PositiveOldLengths k) : Set (Fin k → ℝ) :=
  {τ | ∀ i, 0 ≤ τ i ∧ τ i < s.val i}

abbrev MarkedTwists {k : ℕ} (s : PositiveOldLengths k) := ↥(markedTwistBox s)

/-- Independent normalized physical twist lengths, with one period per old
waist. The density against the restricted Lebesgue measure is `1/∏ sᵢ`. -/
def markedTwistProbability {k : ℕ} (s : PositiveOldLengths k) : Measure (Fin k → ℝ) :=
  (∏ i, ENNReal.ofReal (s.val i))⁻¹ • (volume.restrict (markedTwistBox s))

theorem markedTwistProbability_isProbabilityMeasure {k : ℕ} (s : PositiveOldLengths k) :
    IsProbabilityMeasure (markedTwistProbability s) := by
  have hBox : markedTwistBox s = Set.pi univ (fun i => Ico 0 (s.val i)) := by
    ext τ
    simp [markedTwistBox]
  refine ⟨?_⟩
  rw [markedTwistProbability,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,hBox,
    Real.volume_pi_Ico]
  simp only [sub_zero]
  exact ENNReal.inv_mul_cancel
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (ENNReal.ofReal_pos.2 (s.property i)).ne'))
    (ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top))

abbrev markedComplementLengths {n k : ℕ} (hn : 2*k ≤ n) (s : PositiveOldLengths k) : Fin (n-k) → ℝ :=
  activeBoundaryLengths (show k ≤ n-k by omega) s.val

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B0 : SourceBundle A AC.complete_domain}
  (W0 : ClassicalWPSource B0) (D : ClassicalBorderedSlices W0)
  {g n k : ℕ} (o : PantsStarOrbit T g n k) (hg : 2 ≤ g) (hn : 2*k ≤ n)

/-- The fixed-s law is normalized on its own original WP slice. -/
def markedComplementWP (s : PositiveOldLengths k) :
    Measure (G.Moduli g (n-k) (markedComplementLengths hn s)) :=
  let μ := G.wpMeasure g (n-k) (markedComplementLengths hn s)
  (μ Set.univ)⁻¹ • μ

include hg in
theorem markedComplementWP_isProbabilityMeasure (s : PositiveOldLengths k) (hk : 1 ≤ k) :
    IsProbabilityMeasure (markedComplementWP (G:=G) (g:=g) hn s) := by
  let L := markedComplementLengths hn s
  let μ := G.wpMeasure g (n-k) L
  have hL : ∀ i, 0 ≤ L i := activeBoundaryLengths_nonneg _ _ (fun i => (s.property i).le)
  have hStable : Stable g (n-k) := by unfold Stable; omega
  have hN : 1 ≤ n-k := by omega
  have hC := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g (n-k) hStable hN
  have hV : cuspVolume G g (n-k) ≤ wpVolume G g (n-k) L := by
    have h := (WP.V5.CoefficientsVolume.Continuation.geometric_boundary_majorant_nonempty P G g (n-k)
      hStable hN L hL).1
    simpa only [one_mul] using (le_div_iff₀ hC).mp h
  have hp : 0 < wpVolume G g (n-k) L := hC.trans_le hV
  have hnz : μ univ ≠ 0 := by
    intro h
    change 0 < (μ univ).toReal at hp
    rw [h,ENNReal.toReal_zero] at hp
    exact (lt_irrefl 0) hp
  refine ⟨?_⟩
  rw [markedComplementWP,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel hnz (G.finite_volume g (n-k) L hStable hL)

/-- The named old geodesics are actual axes of one adapted ordinary FN
chart. Lengths and twists use the same coordinate for each marked old
waist. This data is supplied by the classical marked gluing construction. -/
structure PhysicalMarkedPantsFN where
  pants : let S := W0.typeData g n (by unfold Stable; omega)
    ReferencePants S.reference S.referencePeripheral g
  fn : ClassicalFNCoordinates pants
  slots : Fin k ↪ Fin (pantsDimension g n)

/-- The readout of physical FN gluing is one original decorated sample. Its
marked lengths, twists and physical old cuffs are read in the same chart. -/
def ReadsPhysicalMarkedPantsFN (F : PhysicalMarkedPantsFN AC W0 (k:=k) (n:=n) hg)
    (s : PositiveOldLengths k) (τ : MarkedTwists s) (p : FixedBorderPantsPoint o) : Prop :=
  let S := W0.typeData g n (by unfold Stable; omega)
  (∀ j, H.length (p.2.val j) = s.val j) ∧
  ∃ (ρ : MarkedRepresentation S.referencePeripheral) (q : PSL2),
    S.moduli (toUnmarkedClass ρ) = p.1 ∧
    ∀ i : Fin k,
      (F.fn.chart (WP.V5.Local.FN.toMarkedClass ρ)).val.1 (F.slots i) = s.val i ∧
      (F.fn.chart (WP.V5.Local.FN.toMarkedClass ρ)).val.2 (F.slots i) = τ.val i ∧
      SameBoundaryDeckClass (A.model g n p.1).surface
        (((A.model g n p.1).curves.representative (A.primitiveEquiv g n p.1 (p.2.val i))).deck : DeckIsometry)
        (q * ρ.val.hom (F.pants.axis (F.slots i)).deck * q⁻¹)

/-- The fixed-s component in the actual gluing is the original WP sample
`Y` on the marked length slice, with the exact same positive old labels. -/
def ReadsFixedWPComplement (s : PositiveOldLengths k)
    (Y : G.Moduli g (n-k) (markedComplementLengths hn s)) (p : FixedBorderPantsPoint o) : Prop :=
  let hs : Stable g (n-k) := by unfold Stable; omega
  let S := W0.typeData g (n-k) hs
  let L := markedComplementLengths hn s
  let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k+1))
  let E := Cuts.cut o.val p.1 p.2.val p.2.property
  let C := E.piece c
  let hr : k ≤ n-k := by omega
  ∃ (ρ : WP.V5.Local.BorderedWP.MarkedRepresentation S.referencePeripheral L)
    (coord : CoreCoordinateRealization C.model.surface (WP.V5.Local.BorderedWP.markedImage ρ)) (q : PSL2),
    (D.typeSource g (n-k) hs).toOriginal L
      (activeBoundaryLengths_nonneg hr s.val (fun i => (s.property i).le))
      (WP.V5.Local.BorderedWP.toModuli ρ) = Y ∧
    (∀ i : Fin k, ∃ j : Fin C.model.boundaries,
      (E.halfSideEquiv c j).val.1 = i ∧
      SameBoundaryDeckClass C.model.surface
        ((C.model.curves.representative (C.boundary.curve j)).deck : DeckIsometry)
        (coord.coordinate * ρ.val.hom (S.referencePeripheral.generator (Fin.castLE hr i)) * coord.coordinate⁻¹)) ∧
    (∀ (x : ℍ) (hx : x ∈ CoreCover.coreDomain (WP.V5.Local.BorderedWP.markedImage ρ).val.group),
      C.point (coord.point ⟨projection (WP.V5.Local.BorderedWP.markedImage ρ) x,⟨x,hx,rfl⟩⟩) =
        (A.model g n p.1).surface.project (q • x)) ∧
    ∀ (i : Fin (n-k)) (j : {j : Fin n // (T.cut o.val).cuspVertex j = c}),
      (Fintype.equivFin ((T.cut o.val).Boundary c)).symm (pantsStarActualComplementLabels T o hn i) =
        Sum.inl j →
      let parent := W0.typeData g n (by unfold Stable; omega)
      SameBoundaryDeckClass (A.model g n p.1).surface
        (pslToIsometryHom ((parent.sourceCusps p.1).peripheral.generator j.val : PSL2))
        (q * ρ.val.hom (S.referencePeripheral.generator i) * q⁻¹)

/-- Ordinary full-orbifold, fixed-positive-length and twistwise WP input.
`campbell` relates its exact canonical version to the unconditioned
original WP law. `relative_integral` unfolds an independent marked
interior orbit in the same positive-boundary component. The latter applies
at each positive vector and each allowed twist, not merely almost surely
in the old length-and-twist variables. -/
structure ClassicalFixedBorderPantsSource where
  adapted : PhysicalMarkedPantsFN AC W0 (k:=k) (n:=n) hg
  glue : ∀ (s : PositiveOldLengths k), MarkedTwists s →
    G.Moduli g (n-k) (markedComplementLengths hn s) → FixedBorderPantsPoint o
  physical : ∀ s τ Y, ReadsPhysicalMarkedPantsFN AC W0 o hg adapted s τ (glue s τ Y)
  same_complement : ∀ s τ Y, ReadsFixedWPComplement AC Cuts W0 D o hg hn s Y (glue s τ Y)
  chartPoint : let S := W0.typeData g n (by unfold Stable; omega)
    MarkedClass S.referencePeripheral → FixedBorderPantsPoint o
  chart_sound : let S := W0.typeData g n (by unfold Stable; omega)
    ∀ ρ : MarkedRepresentation S.referencePeripheral,
      let p := chartPoint (WP.V5.Local.FN.toMarkedClass ρ)
      S.moduli (toUnmarkedClass ρ) = p.1 ∧ ∃ q : PSL2, ∀ i : Fin k,
        SameBoundaryDeckClass (A.model g n p.1).surface
          (((A.model g n p.1).curves.representative (A.primitiveEquiv g n p.1 (p.2.val i))).deck : DeckIsometry)
          (q * ρ.val.hom (adapted.pants.axis (adapted.slots i)).deck * q⁻¹)
  chart_surjective : Function.Surjective chartPoint
  campbell : ∀ (f : FixedBorderPantsPoint o → ℝ≥0∞),
    Measurable (f ∘ chartPoint) →
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      ∑' κ : {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ}, f ⟨X,κ⟩) →
    (∀ s τ, Measurable (fun Y => f (glue s τ Y))) →
    (∫⁻ X : G.Moduli g n (fun _ => 0),
      ∑' κ : {κ : Fin k → H.Primitive g n X // T.orbitMem o.val X κ}, f ⟨X,κ⟩
        ∂G.wpMeasure g n (fun _ => 0)) =
    (∫⁻ x : Fin k → ℝ,
      if hx : ∀ i, 0 < x i then
        let s : PositiveOldLengths k := ⟨x,hx⟩
        (∏ i, ENNReal.ofReal (x i)) *
          (∫⁻ τ : Fin k → ℝ,
            if hτ : τ ∈ markedTwistBox s then
              ∫⁻ Y, f (glue s ⟨τ,hτ⟩ Y) ∂G.wpMeasure g (n-k) (markedComplementLengths hn s)
            else 0 ∂markedTwistProbability s)
      else 0)
  relative_measurable : ∀ (s : PositiveOldLengths k) (τ : MarkedTwists s)
    {ν : ℕ} (a : T.Orbit g (n-k) ν) (b : ℝ),
    Measurable (fun Y => fixedBorderOrbitSimplexCount AC Cuts o hn (glue s τ Y) a b)
  relative_integral : ∀ (s : PositiveOldLengths k) (τ : MarkedTwists s)
    {ν : ℕ} (a : T.Orbit g (n-k) ν) (b : ℝ), 0 ≤ b →
    (∫⁻ Y, fixedBorderOrbitSimplexCount AC Cuts o hn (glue s τ Y) a b ∂markedComplementWP hn s) =
      conditionalComplementOrbitIntegral T a (show k ≤ n-k by omega) s.val b

end WP.V5.Stage1.LiteralCutTransplant
