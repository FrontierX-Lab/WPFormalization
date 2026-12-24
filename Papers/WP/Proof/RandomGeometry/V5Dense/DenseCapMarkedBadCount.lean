import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkedMeanOrbits
import Papers.WP.Proof.Geometry.PlanarFirstMoment.Partition

/-! A fixed cusp-type bad-cap count runs over the actual native one-edge
cuts of the canonical star descriptors, once per cut. The planar child
is selected intrinsically by its genus. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter Finset
open scoped ENNReal UpperHalfPlane MatrixGroups
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.SinglePlanar
open WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H) {g n k : ℕ}

abbrev OriginalCapOrbit := GeneralPlanarStarOrbit T g n 1 (fun _ => k)

/-- The actual planar child of the star descriptor; the positive-genus
complement cannot be exchanged with it. -/
def originalCapOrbitChild (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k)) :
    Fin (T.cut o.val).components :=
  (generalPlanarOrbitLabelIso T o).vertexEquiv (Fin.succ (0:Fin 1))

theorem original_cap_orbit_child_genus (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k)) :
    (T.cut o.val).genus (originalCapOrbitChild T o)=0 := by
  rw [originalCapOrbitChild,(generalPlanarOrbitLabelIso T o).genus_eq]
  simp [generalPlanarStarCut]

theorem original_cap_orbit_child_boundary_count
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k)) :
    (T.cut o.val).boundaryCount (originalCapOrbitChild T o)=k+1 := by
  rw [originalCapOrbitChild,←(generalPlanarOrbitLabelIso T o).boundaryCount_eq]
  exact generalPlanarStarCut_leaf_boundaryCount g n 1 (fun _ => k) (generalPlanarOrbitLabel T o) 0

theorem original_cap_orbit_child_unique (hg : 1 ≤ g)
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k))
    (v : Fin (T.cut o.val).components) (hv : (T.cut o.val).genus v=0) :
    v=originalCapOrbitChild T o := by
  obtain ⟨j,rfl⟩ := (generalPlanarOrbitLabelIso T o).vertexEquiv.surjective v
  rw [(generalPlanarOrbitLabelIso T o).genus_eq] at hv
  revert hv
  refine Fin.cases ?_ (fun i => ?_) j
  · intro hv
    have h : g=0 := by simpa [generalPlanarStarCut] using hv
    omega
  · intro _
    have hi : i=(0:Fin 1) := Subsingleton.elim _ _
    simp [hi,originalCapOrbitChild]

abbrev OriginalCapFibre (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k)) (x : PositiveLengths 1) :=
  G.Moduli ((T.cut o.val).genus (originalCapOrbitChild T o))
    ((T.cut o.val).boundaryCount (originalCapOrbitChild T o))
    ((T.cut o.val).boundaryLengths x.val (originalCapOrbitChild T o))

variable {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W0 : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W0)
  (MI : MirzakhaniIntegration G H T)
  (W : ℝ)
  (beta : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

abbrev OriginalCapChildFamily (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k)) :=
  ∀ p : ActualPoint A hc beta (T.cut o.val) W,
    PieceTuple (G:=G) (T.cut o.val) (actualLengths A hc beta (T.cut o.val) W p).val

/-- The original child family on the same incidences and physical lengths, with the lift displayed. -/
abbrev OriginalCapChildFamilyAtLift
    (lift : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (lift X).group)
    (o : OriginalCapOrbit T (g := g) (n := n) (k := k)) :=
  ∀ p : ActualPointAtLift A hc lift labels (T.cut o.val) W,
    PieceTuple (G := G) (T.cut o.val) (actualLengthsAtLift A hc lift labels (T.cut o.val) W p).val

/-- The primary (P.3) count at fixed cusp type: each cap of an actual
star shape is tested on its specific genuine planar side. -/
def originalMarkedBadCapCount
    (F : ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k), OriginalCapChildFamily T (hc:=hc) W beta o)
    (E : ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k), ∀ x : PositiveLengths 1,
      Set (OriginalCapFibre T o x))
    (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k),
    trueShapeSum A hc beta (T.cut o.val) W W0 Slices (T.cut_stable o.val) (F o)
      (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val) (originalCapOrbitChild T o) (E o)) X

include MI in
/-- The genuine bad cap count at one cusp type obeys the incidence
weighted mean bound, for a common fibre bad-probability envelope.
The Borel and isometry-invariant geometric bad screen remains explicit.
The fibre bounds are needed only for almost every physical
waist length under the same disintegration. -/
theorem exists_original_bad_cap_count_mean_bound_ae
    (hg : 2 ≤ g) (hN : 2 ≤ n) (hLabels : SourceLabelsAgree A hc beta W0 (by unfold WP.Stable; omega)) :
    ∃ F : ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k), OriginalCapChildFamily T (hc:=hc) W beta o,
      (∀ o, PointwiseReindexedFamily A hc beta (T.cut o.val) W W0 Slices (T.cut_stable o.val) (F o)) ∧
      ∀ (E : ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k), ∀ x : PositiveLengths 1,
        Set (OriginalCapFibre T o x))
      (a : ℝ≥0∞), a ≠ ⊤ →
      (∀ o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E o))) →
      (∀ o, InvariantObservable W0 Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val) (originalCapOrbitChild T o) (E o))) →
      (∀ o, ∀ᵐ x ∂positiveWaistWindowMeasure W,
        Nonempty (PieceTuple (G:=G) (T.cut o.val) x.val) →
        let D := T.cut o.val
        let c := originalCapOrbitChild T o
        let μ := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
        (μ univ)⁻¹ * μ (E o x) ≤ a) →
      Measurable (originalMarkedBadCapCount T Slices W beta F E) ∧
      (∫⁻ X, originalMarkedBadCapCount T Slices W beta F E X ∂wpProbability G g n) ≤
      a * ∫⁻ X, (H.planarCount X k W : ℝ≥0∞) ∂wpProbability G g n := by
  classical
  have hg' : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := by intro h; have := congrArg Prod.fst h; simp only at this; omega
  have h20 : (g,n) ≠ (2,0) := by intro h; have := congrArg Prod.snd h; simp only at this; omega
  choose F hF hBound using (fun o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k) =>
    exists_original_one_orbit_bad_cap_mean_bound_ae Slices T MI W beta o.val hg' hLabels h11 h20)
  refine ⟨F,hF,?_⟩
  intro E a ha hm hi hp
  have each (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k)) :=
    hBound o (originalCapOrbitChild T o) (E o) a ha (hm o) (hi o) (hp o)
  refine ⟨Finset.measurable_sum _ (fun o _ => (each o).1),?_⟩
  unfold originalMarkedBadCapCount
  rw [lintegral_finsetSum _ (fun o _ => (each o).1)]
  refine (Finset.sum_le_sum (fun o _ => (each o).2)).trans_eq ?_
  rw [←Finset.mul_sum]
  congr 1
  have hFTest : Measurable (pantsWindowTest (fun _ : Fin 1 => Icc 0 W)) :=
    pantsWindowTest_measurable _ (fun _ => measurableSet_Icc)
  simp_rw [single_planar_count_eq_star T (by omega : 1≤ g),generalPlanarStarWindowSum,tsum_fintype]
  rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val _ hFTest)]

include MI in
/-- Pointwise-fibre version of the original marked mean bound. -/
theorem exists_original_bad_cap_count_mean_bound
    (hg : 2 ≤ g) (hN : 2 ≤ n) (hLabels : SourceLabelsAgree A hc beta W0 (by unfold WP.Stable; omega)) :
    ∃ F : ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k), OriginalCapChildFamily T (hc:=hc) W beta o,
      (∀ o, PointwiseReindexedFamily A hc beta (T.cut o.val) W W0 Slices (T.cut_stable o.val) (F o)) ∧
      ∀ (E : ∀ o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k), ∀ x : PositiveLengths 1,
        Set (OriginalCapFibre T o x))
      (a : ℝ≥0∞), a ≠ ⊤ →
      (∀ o, Measurable (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) (E o))) →
      (∀ o, InvariantObservable W0 Slices (T.cut o.val) (T.cut_stable o.val)
        (badCutChildTest Slices (T.cut o.val) (T.cut_stable o.val) (originalCapOrbitChild T o) (E o))) →
      (∀ o x, MeasurableSet (E o x)) →
      (∀ o, ∀ x : PositiveLengths 1, (∀ e, x.val e ≤ W) →
        let D := T.cut o.val
        let c := originalCapOrbitChild T o
        let μ := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
        (μ univ)⁻¹ * μ (E o x) ≤ a) →
      Measurable (originalMarkedBadCapCount T Slices W beta F E) ∧
      (∫⁻ X, originalMarkedBadCapCount T Slices W beta F E X ∂wpProbability G g n) ≤
      a * ∫⁻ X, (H.planarCount X k W : ℝ≥0∞) ∂wpProbability G g n := by
  obtain ⟨F,hF,hBound⟩ := exists_original_bad_cap_count_mean_bound_ae T Slices MI W beta hg hN hLabels
  refine ⟨F,hF,?_⟩
  intro E a ha hm hi _hE hp
  refine hBound E a ha hm hi ?_
  intro o
  filter_upwards [ae_restrict_mem (measurableSet_positiveWaistWindow W)] with x hx
  exact fun _ => hp o x hx


end WP.V5.DenseCapCount
