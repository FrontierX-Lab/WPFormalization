import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverNativeScreenCollapse
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualSelectedCutoff

/-! Identify the native rejection count with the original marked
P.3 fibre sum. An accepted marked cap has the exact native cutoff
at the chosen physical planar component of its singleton waist. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.CuspOpening
open WP.V5.GenuineChildCut WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  (Slices : ClassicalBorderedSlices W) (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
local notation "J" => ↥(crossoverCapBand g)
local notation "L" => crossoverCapLength g
local notation "O" j:max => OriginalCapOrbit T (g:=g) (n:=n) (k:=(j).val+2)
local notation "C" X:max => NativeCrossoverCandidates A hc T β X

private theorem card_sigma_filter {Idx : Type*} [Fintype Idx] {V : Idx → Type*}
    [∀ j, Fintype (V j)] (bad : (j : Idx) → V j → Prop) :
    ((Finset.univ : Finset (Σ j, V j)).filter (fun s => bad s.1 s.2)).card =
      ∑ j : Idx, ((Finset.univ : Finset (V j)).filter (bad j)).card := by
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_sigma]

/-- Each rejected candidate is tested at its own exact conditional WP
length-fibre and cap index. -/
def nativeCrossoverMarkedBad
    (F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) L β o)
    (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
    (X : G.Moduli g n (fun _=>0)) (s : C X) : Prop :=
  let j := s.1
  let o := s.2.1
  let p : ActualPoint A hc β (T.cut o.val) L := ⟨X,s.2.2⟩
  F j o p (originalCapOrbitChild T o) ∈ E j o (actualLengths A hc β (T.cut o.val) L p)

theorem native_crossover_marked_reject_count_eq
    (F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) L β o)
    (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
    (X : G.Moduli g n (fun _=>0)) :
    ((nativeCrossoverFailures A hc T β X (nativeCrossoverMarkedBad T β F E X)).card:ℝ≥0∞) =
      ∑ j : J, originalMarkedBadCapCount T Slices L β (F j) (E j) X := by
  let V (j : J) := NativePlanarStarCandidates A hc T β L X (fun _ : Fin 1 => j.val+2)
  let reject (j : J) (s : V j) := nativeCrossoverMarkedBad T β F E X ⟨j,s⟩
  change ((((Finset.univ : Finset (Σ j, V j)).filter (fun s => reject s.1 s.2)).card):ℝ≥0∞) = _
  rw [card_sigma_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (original_marked_bad_count_eq_native_rejects A hc T β L X Slices (j.val+2) (F j) (E j)).symm

/-- The primitive-curve-selected planar vertex used by the spectral trial
is the same child selected by every valid labelled descriptor isomorphism. -/
theorem native_crossover_planar_vertex_eq_marked (hg : 0<g)
    (X : G.Moduli g n (fun _=>0)) (s : C X)
    (I : MulticurveCutData.Isomorphism
      (actualDescriptor A hc β (T.cut s.2.1.val) L ⟨X,s.2.2⟩) (T.cut s.2.1.val)) :
    nativeCrossoverPlanarVertex A hc T β X s =
      I.vertexEquiv.symm (originalCapOrbitChild T s.2.1) := by
  let D := actualDescriptor A hc β (T.cut s.2.1.val) L ⟨X,s.2.2⟩
  let d : Fin D.components := nativeCrossoverPlanarVertex A hc T β X s
  have h0 : D.genus d = 0 := (native_crossover_planar_vertex_shape A hc T β X s).1
  have he : I.vertexEquiv d = originalCapOrbitChild T s.2.1 :=
    original_cap_orbit_child_unique T hg s.2.1 _ ((I.genus_eq d).trans h0)
  exact I.vertexEquiv.eq_symm_apply.mpr he

/-- A sound measurable marked rejection screen transports every accepted
sample to the Geometric P.2 cutoff of that very singleton candidate. -/
theorem native_crossover_cutoff_of_marked_good
    (F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) L β o)
    (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
    (hg : 0<g)
    (hF : ∀ (j : J) (o : O j), PointwiseReindexedFamily A hc β (T.cut o.val) L W Slices
      (T.cut_stable o.val) (F j o))
    (a e : ℝ≥0∞)
    (hSound : ∀ (j : J) (o : O j) (x : PositiveLengths 1), physicalBadOpeningFibre Slices (T.cut o.val)
      (T.cut_stable o.val) (originalCapOrbitChild T o) x a e ⊆ E j o x)
    (X : G.Moduli g n (fun _=>0)) (s : C X) (hs : ¬nativeCrossoverMarkedBad T β F E X s) :
    nativeCrossoverCapHasCutoff T β X s a e := by
  let o := s.2.1
  let p : ActualPoint A hc β (T.cut o.val) L := ⟨X,s.2.2⟩
  have hGood : F s.1 o p (originalCapOrbitChild T o) ∉ physicalBadOpeningFibre
      Slices (T.cut o.val) (T.cut_stable o.val) (originalCapOrbitChild T o)
      (actualLengths A hc β (T.cut o.val) L p) a e :=
    fun h => hs (hSound _ _ _ h)
  obtain ⟨I,_,hCut,_⟩ := actual_selected_child_has_opened_cutoff Slices T β L o _ (hF s.1 o) p a e hGood
  have hEq := native_crossover_planar_vertex_eq_marked T β hg X s I
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  let := chosenSourceLift_discrete B.surface
  let := chosenSourceLift_free B.surface
  let σ := s.2.2.val
  let J₀ := MarkedCut.orderedCut l.group (nativeTuple B (hc g n X) l σ)
  let Q (d : Fin (descriptor B (hc g n X) l (β X) σ).components) :=
    let z := nativeMarkedCutChildPoint B (hc g n X) l (β X) σ d
    HasOpeningCutoff (pieceGroup l.group J₀ z)
      (OrbitSurface.projection (pieceGroup l.group J₀ z) '' pieceDomain l.group J₀ z) a e
  change Q (I.vertexEquiv.symm (originalCapOrbitChild T o)) at hCut
  change Q (nativeCrossoverPlanarVertex A hc T β X s)
  exact hEq.symm ▸ hCut

end WP.V5.DenseCapCount
