import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkedBadCount

/-! Reading the actual P.3 marked count as a good event on its original
sample: a single rejected native cap charges one to the sum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter Finset
open scoped ENNReal UpperHalfPlane MatrixGroups Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W₀ : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W₀)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n k : ℕ} (W : ℝ)
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

/-- A rejected actual selected child contributes one, on the same parent
surface and the same genuine marked tuple. -/
theorem one_le_original_marked_bad_count_of_rejected_child
    (F : ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k), OriginalCapChildFamily T (hc:=hc) W β o)
    (E : ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k), ∀ x : PositiveLengths 1,
      Set (OriginalCapFibre T o x))
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k))
    (p : ActualPoint A hc β (T.cut o.val) W)
    (hBad : F o p (originalCapOrbitChild T o) ∈ E o (actualLengths A hc β (T.cut o.val) W p)) :
    1 ≤ originalMarkedBadCapCount T Slices W β F E p.1 := by
  classical
  unfold originalMarkedBadCapCount
  apply le_trans ?_ (Finset.single_le_sum (f:=fun o =>
    trueShapeSum A hc β (T.cut o.val) W W₀ Slices (T.cut_stable o.val) (F o)
      (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val) (originalCapOrbitChild T o) (E o)) p.1)
    (fun _ _ => zero_le) (Finset.mem_univ o))
  unfold trueShapeSum
  refine le_trans ?_ (ENNReal.le_tsum p.2.val)
  rw [dite_eq_left p.2.property]
  change 1 ≤ (E o (actualLengths A hc β (T.cut o.val) W p)).indicator
    (fun _ => (1:ℝ≥0∞)) (F o p (originalCapOrbitChild T o))
  rw [indicator_of_mem hBad]

/-- P.3 on a finite band of physical lengths and cusp counts. Markov is
applied to the genuine marked WP count. At every point of the complementary
measurable event all actual candidates in the band pass. -/
theorem original_marked_window_no_rejections {J : Type*} [Fintype J]
    (k : J → ℕ) (L : J → ℝ)
    (F : ∀ j : J, ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k j),
      OriginalCapChildFamily T (hc:=hc) (L j) β o)
    (E : ∀ j : J, ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k j),
      ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x))
    (hm : Measurable (fun X => ∑ j, originalMarkedBadCapCount T Slices (L j) β (F j) (E j) X)) :
    let B := fun X => ∑ j, originalMarkedBadCapCount T Slices (L j) β (F j) (E j) X
    let Bad := {X | 1 ≤ B X}
    MeasurableSet Bad ∧ wpProbability G g n Bad ≤ (∫⁻ X, B X ∂wpProbability G g n) ∧
    ∀ (j : J) (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k j))
      (p : ActualPoint A hc β (T.cut o.val) (L j)), p.1 ∉ Bad →
      F j o p (originalCapOrbitChild T o) ∉ E j o (actualLengths A hc β (T.cut o.val) (L j) p) := by
  classical
  intro B Bad
  refine ⟨measurableSet_le measurable_const hm,meas_le_lintegral₀ hm.aemeasurable (fun _ hx => hx),?_⟩
  intro j o p hp hReject
  have h₁ := one_le_original_marked_bad_count_of_rejected_child Slices T (L j) β (F j) (E j) o p hReject
  have h₂ : originalMarkedBadCapCount T Slices (L j) β (F j) (E j) p.1 ≤ B p.1 :=
    Finset.single_le_sum (f:=fun j => originalMarkedBadCapCount T Slices (L j) β (F j) (E j) p.1)
      (fun _ _ => zero_le) (Finset.mem_univ j)
  exact hp (h₁.trans h₂)

end WP.V5.DenseCapCount
