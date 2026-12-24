import Papers.WP.Proof.RandomGeometry.V5CuspOpening.SelectedCapFibre
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.IntrinsicCapScreen
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.Classical

/-! The canonical degree-one chart can be read on the actual selected
child fibre. The physical boundary index, WP measure and intrinsic
cutoff descend through the same labelled moduli identification. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP WP.V5.CuspOpening WP.V5.DenseGeometry
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.GenuineChildCut

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  (Slices : ClassicalBorderedSlices W)

/-- The rejection predicate on the original WP slice, for its true
represented core, with no reference to other labels or the parent's orbit. -/
def originalSliceHasOpeningCutoff (g m : ℕ) (hs : WP.Stable g m)
    (L : Fin m → ℝ) (hL : ∀ i, 0 ≤ L i) (a E : ℝ≥0∞) (Y : G.Moduli g m L) : Prop :=
  moduliHasOpeningCutoff a E (((Slices.typeSource g m hs).toOriginal L hL).symm Y)

private theorem reindex_slice_has_opening_cutoff (g m : ℕ) (hs : WP.Stable g m)
    (L : Fin m → ℝ) (hL : ∀ i, 0 ≤ L i) (σ : Equiv.Perm (Fin m)) :
    ∃ e : G.Moduli g m L ≃ᵐ G.Moduli g m (L ∘ σ),
      MeasurePreserving e (G.wpMeasure g m L) (G.wpMeasure g m (L ∘ σ)) ∧
      ∀ (Y : G.Moduli g m L) (a E : ℝ≥0∞),
        originalSliceHasOpeningCutoff Slices g m hs (L ∘ σ) (fun j => hL (σ j)) a E (e Y) ↔
          originalSliceHasOpeningCutoff Slices g m hs L hL a E Y := by
  obtain ⟨e,hMeasure,hGeom⟩ :=
    WP.V5.BoundaryRelabelProposal.Classical.stable_boundary_relabel W Slices g m hs L hL σ
  refine ⟨e,hMeasure,?_⟩
  intro Y a E
  let A₀ := (Slices.typeSource g m hs).toOriginal L hL
  let A₁ := (Slices.typeSource g m hs).toOriginal (L ∘ σ) (fun j => hL (σ j))
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (A₀.symm Y)
  obtain ⟨η,hη⟩ := Quot.exists_rep (A₁.symm (e Y))
  have hρ' : toModuli ρ = A₀.symm Y := hρ
  have hη' : toModuli η = A₁.symm (e Y) := hη
  have hY₀ : A₀ (toModuli ρ) = Y := by rw [hρ',A₀.apply_symm_apply]
  have hY₁ : A₁ (toModuli η) = e Y := by rw [hη',A₁.apply_symm_apply]
  have hSame : e (A₀ (toModuli ρ)) = A₁ (toModuli η) := by rw [hY₀,hY₁]
  obtain ⟨C,hC⟩ := hGeom ρ η hSame
  change moduliHasOpeningCutoff a E (A₁.symm (e Y)) ↔ moduliHasOpeningCutoff a E (A₀.symm Y)
  rw [←hρ',←hη',moduliHasOpeningCutoff_toModuli,moduliHasOpeningCutoff_toModuli]
  exact (has_actual_core_opening_cutoff_conjugacy_iff _ _ C hC a E).symm

private theorem canonical_measure_preserving_to_slice
    {g m N : ℕ} (hG : g = 0) (hM : m = N+2)
    (hs : WP.Stable g m) (hS : WP.Stable 0 (N+2))
    (L : ℝ) (hL : 0 ≤ L) (j : Fin m)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (hLengths : f = oneBoundaryLengthsAt j L) :
    ∃ e : G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L) ≃ᵐ G.Moduli g m f,
      MeasurePreserving e (G.wpMeasure 0 (N+2) (oneBoundaryLengths (N+2) L)) (G.wpMeasure g m f) ∧
        ∀ (Y : G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L)) (a E : ℝ≥0∞),
          originalSliceHasOpeningCutoff Slices g m hs f hf a E (e Y) ↔
            originalSliceHasOpeningCutoff Slices 0 (N+2) hS (oneBoundaryLengths (N+2) L)
              (oneBoundaryLengths_nonneg _ _ hL) a E Y := by
  subst g
  subst m
  let L₀ := oneBoundaryLengths (N+2) L
  let σ := Equiv.swap j (0 : Fin (N+2))
  have hzero : σ j = 0 := Equiv.swap_apply_left j 0
  have hVec : L₀ ∘ σ = f := by
    rw [hLengths]
    funext i
    have hPos : (σ i).val = 0 ↔ i = j := by
      change (σ i).val = (0 : Fin (N+2)).val ↔ i = j
      rw [←hzero,Fin.val_inj,σ.injective.eq_iff]
    simp only [L₀,Function.comp_apply,oneBoundaryLengths,oneBoundaryLengthsAt,hPos]
  let K := {q : Fin (N+2) → ℝ // ∀ i, 0 ≤ q i}
  let h0 := oneBoundaryLengths_nonneg (N+2) L hL
  let A₀ (q : K) :=
    ∃ e : G.Moduli 0 (N+2) L₀ ≃ᵐ G.Moduli 0 (N+2) q.val,
      MeasurePreserving e (G.wpMeasure 0 (N+2) L₀) (G.wpMeasure 0 (N+2) q.val) ∧
      ∀ (Y : G.Moduli 0 (N+2) L₀) (a E : ℝ≥0∞),
        originalSliceHasOpeningCutoff Slices 0 (N+2) hs q.val q.property a E (e Y) ↔
          originalSliceHasOpeningCutoff Slices 0 (N+2) hS L₀ h0 a E Y
  have hA : A₀ ⟨L₀ ∘ σ,fun i => h0 (σ i)⟩ := reindex_slice_has_opening_cutoff Slices 0 (N+2) hs L₀ h0 σ
  change A₀ ⟨f,hf⟩
  exact (Subtype.ext hVec : (⟨L₀ ∘ σ,fun i => h0 (σ i)⟩ : K) = ⟨f,hf⟩) ▸ hA

variable (T : MulticurveTopology.{u,v,w,z} G H) {g n N : ℕ}

/-- The canonical boundary-at-zero WP chart is transported to the exact
selected child measure, and it preserves the actual core cutoff predicate. -/
theorem original_cap_fibre_canonical_opening_relabel (hN : 2≤N)
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=N+1)) (x : PositiveLengths 1) :
    let D := T.cut o.val
    let c := originalCapOrbitChild T o
    let L := x.val 0
    let hS : WP.Stable 0 (N+2) := by unfold WP.Stable; omega
    ∃ e : G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L) ≃ᵐ OriginalCapFibre T o x,
      MeasurePreserving e (G.wpMeasure 0 (N+2) (oneBoundaryLengths (N+2) L))
        (G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)) ∧
      ∀ (Y : G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L)) (a E : ℝ≥0∞),
        e Y ∈ physicalBadOpeningFibre Slices D (T.cut_stable o.val) c x a E ↔
          ¬ originalSliceHasOpeningCutoff Slices 0 (N+2) hS (oneBoundaryLengths (N+2) L)
            (oneBoundaryLengths_nonneg _ _ (x.property 0).le) a E Y := by
  intro D c L hS
  obtain ⟨e,hM,hGeom⟩ := canonical_measure_preserving_to_slice Slices
    (original_cap_orbit_child_genus T o) (original_cap_orbit_child_boundary_count T o)
    (T.cut_stable o.val c) hS L (x.property 0).le (originalCapWaistIndex T o)
    (D.boundaryLengths x.val c) (cutLengthFace D x c).nonnegative
    (original_cap_child_boundary_lengths_at_waist T o x.val)
  exact ⟨e,hM,fun Y a E => (hGeom Y a E).not⟩

include Slices in
/-- It is enough to establish raw degree-one dominance in the canonical
labelled BMZ chart. The same map proves dominance on the selected child
fibre, without changing its boundary length or relabelling a measured test. -/
theorem original_cap_degree_one_chart_domination_of_boundary_first (hN : 2≤N)
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=N+1)) (x : PositiveLengths 1)
    (realize : FiniteTree × Equiv.Perm (Fin N) →
      G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) (x.val 0))) (hm : Measurable realize)
    (hDom : labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤
      G.wpMeasure 0 (N+2) (oneBoundaryLengths (N+2) (x.val 0))) :
    let D := T.cut o.val
    let c := originalCapOrbitChild T o
    ∃ realize' : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x,
      Measurable realize' ∧ labelledChartConstant N • Measure.map realize' (labelledCellSum N) ≤
        G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c) := by
  obtain ⟨e,hMP,_⟩ := original_cap_fibre_canonical_opening_relabel Slices T hN o x
  refine ⟨e ∘ realize,e.measurable.comp hm,?_⟩
  rw [←Measure.map_map e.measurable hm,←Measure.map_smul _ e.measurable.aemeasurable,←hMP.map_eq]
  exact Measure.map_mono hDom e.measurable

include Slices in
/-- Formula (O.1) on the actual selected fibre, with its original length
and the sharp quadratic defect. The canonical degree-one dominated
pushforward is the only positive-chart measure input. -/
theorem original_cap_fibre_degree_one_probability_mixture (hN : 2≤N)
    (B₀ : SourceBundle A hc) (hs : WP.Stable 0 (N+2))
    (V : ClassicalWPTypeSource B₀ 0 (N+2) hs) (R₀ : ClassicalFiniteGeometrySource)
    (C : ClassicalFiniteWPDictionary B₀ N hs V R₀)
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=N+1)) (x : PositiveLengths 1)
    (realize : FiniteTree × Equiv.Perm (Fin N) →
      G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) (x.val 0))) (hm : Measurable realize)
    (hDom : labelledChartConstant N • Measure.map realize (labelledCellSum N) ≤
      G.wpMeasure 0 (N+2) (oneBoundaryLengths (N+2) (x.val 0))) :
    let D := T.cut o.val
    let c := originalCapOrbitChild T o
    let ν := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
    let p := cuspVolume G 0 (N+2)/(ν univ).toReal
    ∃ realize' : FiniteTree × Equiv.Perm (Fin N) → OriginalCapFibre T o x,
      Measurable realize' ∧ 0≤1-p ∧ 1-p≤(x.val 0)^2/16 ∧
      ∃ R : Measure (OriginalCapFibre T o x), IsProbabilityMeasure R ∧
        (ν univ)⁻¹ • ν = ENNReal.ofReal p •
          Measure.map (realize' ∘ C.encode) (wpProbability G 0 (N+2)) + ENNReal.ofReal (1-p) • R := by
  intro D c ν p
  obtain ⟨realize',hm',hDom'⟩ :=
    original_cap_degree_one_chart_domination_of_boundary_first Slices T hN o x realize hm hDom
  have hLengths : ∀ i, 0 ≤ D.boundaryLengths x.val c i := (cutLengthFace D x c).nonnegative
  have hFinite : ν univ ≠ ⊤ := G.finite_volume _ _ _ (T.cut_stable o.val c) hLengths
  have hRaw : Measure.map (realize' ∘ C.encode) (G.wpMeasure 0 (N+2) (fun _=>0)) ≤ ν := by
    rw [actual_wp_degree_one_raw_law C realize' hm']
    exact hDom'
  have hP := original_cap_child_opening_quadratic_defect T (by omega : 2≤N+1) o x
  have hCount : D.boundaryCount c = N+2 := original_cap_orbit_child_boundary_count T o
  have hVol : cuspVolume G 0 (N+2) = cuspVolume G 0 (D.boundaryCount c) := by rw [hCount]
  have hDefect : 0≤1-p ∧ 1-p≤(x.val 0)^2/16 := by
    simpa only [p,hVol,ν,wpVolume] using hP
  exact ⟨realize',hm',hDefect.1,hDefect.2,actual_wp_opening_probability_mixture_of_dominated
    (hs:=hs) (by omega : 1≤N) (realize' ∘ C.encode) (hm'.comp C.measurable_encode) ν hFinite hRaw⟩

end WP.V5.DenseCapCount
