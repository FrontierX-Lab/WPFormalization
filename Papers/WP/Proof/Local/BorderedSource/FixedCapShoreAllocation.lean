import Papers.WP.Proof.Local.BorderedSource.ActualCapOrbitEquivalence
import Papers.WP.Proof.Local.BorderedSource.OneCuffAwayExactArea

/-! The original area filter is exactly one finite allocation of the
labelled zero ends on each simple interior curve of the actual cap. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.WPSource (ClassicalWPTypeSource)
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicCusps
open WP.V5.Spectral (carrierBoundaryLengths)

universe u v w

/-- Every actual native simple interior primitive determines one finite
label allocation on the original cap. Its original away area is read from
the cardinality of that allocation, with the true inherited cuff as root. -/
theorem actual_fixed_cap_away_area_label_allocation
    {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {Src : SourceBundle A hc}
    {k : ℕ} {hStable : WP.Stable 0 (k+1)}
    (S : ClassicalWPTypeSource Src 0 (k+1) hStable)
    (l₀ : SL2Lift (Deck S.reference.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    (E : {x : FilledPoint l₀.group // x ≠ newPoint l₀.group
      (peripheralCuspClassEquiv S.reference.val l₀ S.referencePeripheral (Fin.last k))} ≃ₜ ℂ)
    (L : Fin 1 → ℝ) (hL : ∀ i, 0 < L i)
    (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral (carrierBoundaryLengths k L))
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    {B : BorderedGeometry.{u,w}}
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (R : BoundaryRealization B) (hB : B.boundaries = 1) (j : Fin B.boundaries)
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) (hInt : B.curves.trace γ ⊆ intrinsicInterior B) :
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let q := curveParam B (R.curve j) 0
    ∃ I : Finset (Fin k), FixedCapAxisSplit hL ρ a I ∧
      (∀ J : Finset (Fin k), FixedCapAxisSplit hL ρ a J → J = I) ∧
      (B.surface.area ((B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ q)).toReal =
        2 * Real.pi * ((I.card : ℝ) - 1) := by
  classical
  dsimp only
  let P := S.referencePeripheral
  let Γ := BorderedWP.markedImage ρ
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let e := markedReferenceDeckEquiv ρ
  let H₀ := liftHomeomorph S.reference.val l₀
  let P₀ := markedCuspPeripherals hL ρ
  let j₀ := Fin.natAdd k (0 : Fin 1)
  let root := e (P.generator j₀)
  have hj₀ : j₀ = Fin.last k := by apply Fin.ext; simp [j₀]
  have hPos : 0 < carrierBoundaryLengths k L j₀ := by
    simpa only [j₀,carrierBoundaryLengths,Fin.append_right] using hL 0
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hLength := (C.marked_axis_class_length_trace B.curves a).1
  rw [hClass] at hLength
  have hSimple : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period) := by
    have h := (CoreCoordinateRealization.native_simple_iff_marked B C γ).mp hs
    rw [hLength] at h
    intro s ht t ht' he
    exact h ht ht' (Subtype.ext he)
  have hAvoid : axisSet (root : PSL2) ⊆ cutOpen Γ cut :=
    (ρ.property.boundary_frontier _ hPos).trans (marked_frontier_in_singletonCutOpen C γ hInt)
  have hAvoid' : axisSet (e (P.generator (Fin.last k)) : PSL2) ⊆ cutOpen Γ cut := hj₀ ▸ hAvoid
  obtain ⟨W,_,hW⟩ := ρ.property.marking
  have hW' : ∀ d : Deck S.reference.val, ∀ z : ℍ, W (d • z) = e d • W z := hW
  let H₁ := H₀.trans (markedOrbitHomeomorph e W hW')
  obtain ⟨D,J,hD,_,_⟩ := actual_reference_axis_jordan_disk P l₀ H₁ E a hSimple
  obtain ⟨c,r,hr,hSame,hSep,hUnique,_⟩ := marked_cut_jordan_shores_of_reference_chart P l₀
    hL ρ a hSimple hAvoid' W hW' (E.trans J) hD
  let I := Finset.univ.filter (fun j : Fin k =>
    downstairsComponent Γ cut (cuspVertex Γ cut P₀ j) = downstairsComponent Γ cut c)
  have hI (j : Fin k) : j ∈ I ↔
      downstairsComponent Γ cut (cuspVertex Γ cut P₀ j) = downstairsComponent Γ cut c := by
    simp [I]
  have hr' : r.val ∈ axisSet (root : PSL2) := by
    change r.val ∈ axisSet (e (P.generator j₀) : PSL2)
    rw [hj₀]
    exact hr
  refine ⟨I,⟨⟨fun _ => hSimple,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩,
    c,r,hr',hSep,hI⟩,?_,?_⟩
  · intro I' hI'
    obtain ⟨_,c',r',hr',hSep',hL'⟩ := hI'
    have hr'' : r'.val ∈ axisSet (e (P.generator (Fin.last k)) : PSL2) := hj₀ ▸ hr'
    have hc' : downstairsComponent Γ cut c' = downstairsComponent Γ cut c :=
      hUnique c' (fun he => hSep' ((hSame r' hr'').trans he.symm))
    apply Finset.ext
    intro i
    rw [hL' i,hI i]
    rw [hc']
  · have hArea := actual_planar_one_cuff_selected_away_area S L hL ρ l C R hB j γ hs hInt c r hr' hSep
    rw [cuspCount_eq_finset_card_of_assigned_labels P₀ c I hI] at hArea
    exact hArea

/-- The exact original away-area cutoff is the sum of the literal labelled
cutoffs. Each actual curve occurs once in this sum when its area matches. -/
theorem actual_fixed_cap_area_cutoff_eq_labelled_sums
    {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {Src : SourceBundle A hc}
    {k : ℕ} {hStable : WP.Stable 0 (k+1)}
    (S : ClassicalWPTypeSource Src 0 (k+1) hStable)
    (l₀ : SL2Lift (Deck S.reference.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    (E : {x : FilledPoint l₀.group // x ≠ newPoint l₀.group
      (peripheralCuspClassEquiv S.reference.val l₀ S.referencePeripheral (Fin.last k))} ≃ₜ ℂ)
    (L : Fin 1 → ℝ) (hL : ∀ i, 0 < L i)
    (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral (carrierBoundaryLengths k L))
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    {B : BorderedGeometry.{u,w}}
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (R : BoundaryRealization B) (hB : B.boundaries = 1) (j : Fin B.boundaries)
    (n : ℕ) (d : ℝ) (F : ℝ → ℝ≥0∞) :
    let q := curveParam B (R.curve j) 0
    (∑ γ ∈ B.curves.short d,
      if SimpleTrace B γ ∧ B.curves.trace γ ⊆ intrinsicInterior B ∧
        (B.surface.area ((B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ q)).toReal =
          2 * Real.pi * ((n : ℝ) - 1)
      then F (B.curves.length γ) else 0) =
    ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard n, ∑ γ ∈ B.curves.short d,
      if SimpleTrace B γ ∧ B.curves.trace γ ⊆ intrinsicInterior B ∧
        FixedCapAxisSplit hL ρ (C.markedAxisEquiv.symm (B.curves.representative γ)) I
      then F (B.curves.length γ) else 0 := by
  classical
  dsimp only
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro γ _
  by_cases hs : SimpleTrace B γ
  · by_cases hInt : B.curves.trace γ ⊆ intrinsicInterior B
    · obtain ⟨I,hI,hUnique,hArea⟩ :=
        actual_fixed_cap_away_area_label_allocation S l₀ E L hL ρ l C R hB j γ hs hInt
      have hAreaCard : 2 * Real.pi * ((I.card : ℝ) - 1) =
          2 * Real.pi * ((n : ℝ) - 1) ↔ I.card = n := by
        constructor
        · intro h
          have hReal := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) h
          have hCast : (I.card : ℝ) = (n : ℝ) := by linarith only [hReal]
          exact_mod_cast hCast
        · intro h
          rw [h]
      simp only [hs,hInt,true_and,hArea,hAreaCard]
      have hOnly : ∀ J : Finset (Fin k),
          FixedCapAxisSplit hL ρ (C.markedAxisEquiv.symm (B.curves.representative γ)) J ↔ J = I :=
        fun J => ⟨hUnique J,fun h => h.symm ▸ hI⟩
      simp only [hOnly]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_powersetCard,Finset.subset_univ,true_and]
    · simp [hInt]
  · simp [hs]

end WP.V5.Local.BorderedSource
