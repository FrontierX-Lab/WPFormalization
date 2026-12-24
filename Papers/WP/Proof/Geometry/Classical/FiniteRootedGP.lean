import Papers.WP.Proof.Geometry.CompactGHPMetric.Transport
import Papers.WP.Proof.Geometry.CompactGHPMetric.Triangle
import Papers.WP.Proof.Geometry.CompactGHPMetric.Symmetry
import Papers.WP.Proof.Geometry.ProperSupportReconstruction.SupportCarrier

/-! The finite rooted GP metric of Löhr–Voisin–Winter on the actual
root-augmented supports, retaining finite measures and the original sum cost. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric MeasureTheory
open scoped ENNReal

namespace WP.V5.MeasuredGeometry.Classical

private def compactAsProper (X : CompactPointedMeasured) : ProperPointedMeasured where
  toPointedMeasured := X.toPointedMeasured
  proper := inferInstance
  locallyFinite := inferInstance

private def compactSupported (X : CompactPointedMeasured) : CompactPointedMeasured where
  toPointedMeasured := (ProperGPSupport.supportCarrier (compactAsProper X)).toPointedMeasured
  compact := by
    change CompactSpace (rootedSupport X.toPointedMeasured)
    exact isCompact_iff_compactSpace.mp
      (ProperGPSupport.rootedSupport_isClosed X.toPointedMeasured).isCompact
  finite := by
    constructor
    change (X.measure.comap (Subtype.val : rootedSupport X.toPointedMeasured → X)) univ < ⊤
    rw [comap_subtype_coe_apply (ProperGPSupport.rootedSupport_isClosed _).measurableSet]
    exact measure_lt_top X.measure _

private theorem uniform_ballMass (X : CompactPointedMeasured) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ b : ℝ≥0∞, 0 < b ∧ b ≤ 1 ∧ ∀ x ∈ X.measure.support, b ≤ X.measure (ball x ρ) := by
  classical
  let U := fun x : X.measure.support => ball x.val (ρ / 2)
  have hcover : X.measure.support ⊆ ⋃ x : X.measure.support, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos hρ)⟩
  obtain ⟨t, ht⟩ := X.measure.isClosed_support.isCompact.elim_finite_subcover U
    (fun _ => isOpen_ball) hcover
  let mass := fun x : X.measure.support => X.measure (U x)
  let b := t.inf mass
  have hpos (x : X.measure.support) : 0 < mass x :=
    (Measure.mem_support_iff_forall x.val).mp x.property _ (ball_mem_nhds _ (half_pos hρ))
  have hInf (s : Finset X.measure.support) : 0 < s.inf mass := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.inf_insert]
      exact lt_min (hpos x) ih
  have hb : 0 < b := hInf t
  refine ⟨min b 1, lt_min hb zero_lt_one, min_le_right _ _, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
  apply (min_le_left b 1).trans ((Finset.inf_le (f := mass) hit).trans ?_)
  apply measure_mono
  intro y hy
  have hyi : dist y i.val < ρ / 2 := mem_ball.mp hy
  have hix : dist i.val x < ρ / 2 := by simpa only [dist_comm] using mem_ball.mp hxi
  exact mem_ball.mpr ((dist_triangle y i.val x).trans_lt (by linarith))

private theorem support_near_of_small_cost {V : Type} [MetricSpace V] [MeasurableSpace V]
    [BorelSpace V] (X Y : CompactPointedMeasured) (i : X → V) (j : Y → V)
    (hi : Isometry i) (hj : Isometry j) {ρ δ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    {b : ℝ≥0∞} (hb : ENNReal.ofReal δ < b)
    (hmass : ∀ x ∈ X.measure.support, b ≤ X.measure (ball x ρ))
    (hL : levyProkhorovEDist (X.measure.map i) (Y.measure.map j) < ENNReal.ofReal δ)
    (hRoot : dist (i X.root) (j Y.root) ≤ δ) (x : X) (hx : x ∈ rootedSupport X.toPointedMeasured) :
    ∃ y ∈ rootedSupport Y.toPointedMeasured, dist (i x) (j y) ≤ 2 * ρ := by
  rcases hx with hx | hx
  · by_contra! hn
    let S := ball (i x) ρ
    have hpre : j ⁻¹' thickening δ S ⊆ Y.measure.supportᶜ := by
      intro y hy hySupport
      obtain ⟨z, hz, hzy⟩ := mem_thickening_iff.mp hy
      have h1 : dist (i x) z < ρ := by simpa only [dist_comm] using mem_ball.mp hz
      have h2 : dist z (j y) < δ := by simpa only [dist_comm] using hzy
      have h3 : dist (i x) (j y) ≤ 2 * ρ :=
        (dist_triangle _ _ _).trans (by linarith)
      exact (hn y (Or.inl hySupport)).not_ge h3
    have hzero : (Y.measure.map j) (thickening δ S) = 0 := by
      rw [Measure.map_apply hj.continuous.measurable isOpen_thickening.measurableSet]
      exact measure_mono_null hpre Y.measure.measure_compl_support
    have hhere : (X.measure.map i) S = X.measure (ball x ρ) := by
      rw [Measure.map_apply hi.continuous.measurable isOpen_ball.measurableSet]
      congr 1
      ext z
      simp only [mem_preimage, mem_ball, hi.dist_eq]
    have hh := left_measure_le_of_levyProkhorovEDist_lt hL (B := S) isOpen_ball.measurableSet
    rw [ENNReal.toReal_ofReal hδ.le, hzero, hhere, zero_add] at hh
    exact hb.not_ge ((hmass x hx).trans hh)
  · have hx' : x = X.root := hx
    subst x
    exact ⟨Y.root, Or.inr rfl, hRoot.trans (by linarith)⟩

private theorem compact_ghp_support_zero_of_compact_gp_zero (X Y : CompactPointedMeasured)
    (hzero : compactGP X.toPointedMeasured Y.toPointedMeasured = 0) :
    compactGHP (compactSupported X).toPointedMeasured (compactSupported Y).toPointedMeasured = 0 := by
  let A := compactSupported X
  let B := compactSupported Y
  apply le_antisymm ?_ (compact_ghp_nonneg A B)
  apply le_of_forall_pos_le_add
  intro ε hε
  let ρ := ε / 4
  have hρ : 0 < ρ := div_pos hε (by norm_num)
  obtain ⟨u, hu, hu1, hmassX⟩ := uniform_ballMass X ρ hρ
  obtain ⟨v, hv, hv1, hmassY⟩ := uniform_ballMass Y ρ hρ
  have huTop : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hu1
  have hvTop : v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hv1
  have huR : 0 < u.toReal := ENNReal.toReal_pos hu.ne' huTop
  have hvR : 0 < v.toReal := ENNReal.toReal_pos hv.ne' hvTop
  let δ := min (ρ / 2) (min (u.toReal / 2) (v.toReal / 2))
  have hδ : 0 < δ := lt_min (half_pos hρ) (lt_min (half_pos huR) (half_pos hvR))
  have hδρ : δ ≤ ρ := (min_le_left _ _).trans (half_le_self hρ.le)
  have hδu : ENNReal.ofReal δ < u := by
    rw [← ENNReal.ofReal_toReal huTop]
    exact (ENNReal.ofReal_lt_ofReal_iff huR).mpr
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self huR)))
  have hδv : ENNReal.ofReal δ < v := by
    rw [← ENNReal.ofReal_toReal hvTop]
    exact (ENNReal.ofReal_lt_ofReal_iff hvR).mpr
      ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hvR)))
  have hsmall : compactGP X.toPointedMeasured Y.toPointedMeasured < δ := hzero ▸ hδ
  obtain ⟨_, ⟨m, hm, rfl⟩, hc⟩ :=
    (csInf_lt_iff (CompactMeasuredComparison.gp_cost_set_bddBelow X Y)
      (CompactMeasuredComparison.gp_cost_set_nonempty X Y)).mp hsmall
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let mBorel : MeasurableSpace (X ⊕ Y) := @borel (X ⊕ Y) instTopologicalSpaceSum
  let _ : MeasurableSpace (X ⊕ Y) := mBorel
  let hBorel : BorelSpace (X ⊕ Y) :=
    ⟨congrArg (fun s => @borel (X ⊕ Y) s) (compact_compatible_sum_topology X Y m hm).symm⟩
  let _ : BorelSpace (X ⊕ Y) := hBorel
  let i : X → X ⊕ Y := Sum.inl
  let j : Y → X ⊕ Y := Sum.inr
  have hi : Isometry i := hm.1
  have hj : Isometry j := hm.2
  let μ := X.measure.map i
  let ν := Y.measure.map j
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  change dist (i X.root) (j Y.root) + levyProkhorovDist μ ν < δ at hc
  have hRoot : dist (i X.root) (j Y.root) ≤ δ :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hc.le
  have hLp : levyProkhorovEDist μ ν < ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_lt_top μ ν).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr
      ((le_add_of_nonneg_left dist_nonneg).trans_lt hc)
  have hLp' : levyProkhorovEDist ν μ < ENNReal.ofReal δ :=
    levyProkhorovEDist_comm μ ν ▸ hLp
  let l : A → X := Subtype.val
  let r : B → Y := Subtype.val
  let f : A ⊕ B → X ⊕ Y := Sum.map l r
  have hf : Function.Injective f :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  let n : MetricSpace (A ⊕ B) := MetricSpace.induced f hf m
  have hn : CompatibleSumMetric A.toPointedMeasured B.toPointedMeasured n :=
    ⟨fun a b => hi (l a) (l b), fun a b => hj (r a) (r b)⟩
  have hF : let _ : MetricSpace (A ⊕ B) := n; Isometry f := fun _ _ => rfl
  have hCost := (@common_ambient_costs_eq_of_isometry (X ⊕ Y) m mBorel hBorel
    A B n hn f hF).1
  have hμ : A.measure.map (i ∘ l) = μ := by
    rw [← Measure.map_map hi.continuous.measurable measurable_subtype_coe]
    exact congrArg (fun q => q.map i) (ProperGPSupport.supportCarrier_measure_map (compactAsProper X))
  have hν : B.measure.map (j ∘ r) = ν := by
    rw [← Measure.map_map hj.continuous.measurable measurable_subtype_coe]
    exact congrArg (fun q => q.map j) (ProperGPSupport.supportCarrier_measure_map (compactAsProper Y))
  have hH : hausdorffDist (range (i ∘ l)) (range (j ∘ r)) ≤ 2 * ρ := by
    apply hausdorffDist_le_of_mem_dist (by positivity)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy, hxy⟩ := support_near_of_small_cost X Y i j hi hj
        hδ hδρ hδu hmassX hLp hRoot (l x) x.property
      exact ⟨j y, ⟨⟨y, hy⟩, rfl⟩, hxy⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, hx, hyx⟩ := support_near_of_small_cost Y X j i hj hi
        hδ hδρ hδv hmassY hLp' (by rwa [dist_comm]) (r y) y.property
      exact ⟨i x, ⟨⟨x, hx⟩, rfl⟩, hyx⟩
  have hUpper := csInf_le (CompactMeasuredComparison.ghp_cost_set_bddBelow A B)
    (show commonAmbientGHPCost A.toPointedMeasured B.toPointedMeasured n ∈ _ from ⟨n,hn,rfl⟩)
  apply hUpper.trans
  rw [hCost]
  change dist (i X.root) (j Y.root) + hausdorffDist (range (i ∘ l)) (range (j ∘ r)) +
    levyProkhorovDist (A.measure.map (i ∘ l)) (B.measure.map (j ∘ r)) ≤ 0 + ε
  rw [hμ, hν]
  dsimp [ρ] at hH hδρ
  linarith

private theorem compact_gp_zero_of_support_isometry (X Y : CompactPointedMeasured)
    (h : RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) :
    compactGP X.toPointedMeasured Y.toPointedMeasured = 0 := by
  obtain ⟨e, he, hmeas⟩ := h
  apply le_antisymm ?_ (CompactMeasuredComparison.compactGP_nonneg X Y)
  apply le_of_forall_pos_le_add
  intro ε hε
  let S := rootedSupport X.toPointedMeasured
  let T := rootedSupport Y.toPointedMeasured
  let p : S := ⟨X.root, Or.inr rfl⟩
  let _ : Nonempty S := ⟨p⟩
  let l : S → X := Subtype.val
  let k : T → Y := Subtype.val
  let r : S → Y := k ∘ e
  have hl : Isometry l := fun _ _ => rfl
  have hk : Isometry k := fun _ _ => rfl
  have hr : Isometry r := hk.comp e.isometry
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let m : MetricSpace (X ⊕ Y) := Metric.glueMetricApprox l r δ hδ
    (fun x y => by rw [hl.dist_eq, hr.dist_eq]; simp [hδ.le])
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (X ⊕ Y) := @borel (X ⊕ Y) instTopologicalSpaceSum
  let i : X → X ⊕ Y := Sum.inl
  let j : Y → X ⊕ Y := Sum.inr
  have hi : Isometry i := Isometry.of_dist_eq fun _ _ => rfl
  have hj : Isometry j := Isometry.of_dist_eq fun _ _ => rfl
  have hm : CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m := ⟨hi,hj⟩
  let _ : BorelSpace (X ⊕ Y) :=
    ⟨congrArg (fun s => @borel (X ⊕ Y) s) (compact_compatible_sum_topology X Y m hm).symm⟩
  have hpair (x : S) : dist (i (l x)) (j (r x)) = δ := Metric.glueDist_glued_points l r δ x
  have hroot : dist (i X.root) (j Y.root) = δ := by
    have hright : r p = Y.root := congrArg Subtype.val he
    simpa [hright] using hpair p
  let μ := X.measure.comap l
  have hμ : μ.map (i ∘ l) = X.measure.map i := by
    rw [← Measure.map_map hi.continuous.measurable hl.continuous.measurable]
    exact congrArg (fun q => q.map i) (ProperGPSupport.supportCarrier_measure_map (compactAsProper X))
  have hν : μ.map (j ∘ r) = Y.measure.map j := by
    have hmr : μ.map r = Y.measure := by
      rw [← Measure.map_map hk.continuous.measurable e.continuous.measurable]
      change ((X.measure.comap l).map e).map k = _
      rw [hmeas]
      exact ProperGPSupport.supportCarrier_measure_map (compactAsProper Y)
    rw [← Measure.map_map hj.continuous.measurable hr.continuous.measurable, hmr]
  have hLp := levyProkhorovDist_le_of_same_measure_pairing μ (i ∘ l) (j ∘ r)
    (hi.comp hl).continuous.measurable (hj.comp hr).continuous.measurable δ hδ.le
    (fun x => (hpair x).le)
  rw [hμ, hν] at hLp
  have hUpper := csInf_le (CompactMeasuredComparison.gp_cost_set_bddBelow X Y)
    (show commonAmbientGPCost X.toPointedMeasured Y.toPointedMeasured m ∈ _ from ⟨m,hm,rfl⟩)
  apply hUpper.trans
  change dist (i X.root) (j Y.root) + levyProkhorovDist (X.measure.map i) (Y.measure.map j) ≤ 0 + ε
  dsimp only [δ] at hroot hLp
  linarith

/-- Ordinary compact finite rooted GP properties on the original raw formula
and original root-augmented-support isometry relation. -/
theorem compact_finite_rooted_gp :
    ∀ X Y Z : CompactPointedMeasured,
      0 ≤ compactGP X.toPointedMeasured Y.toPointedMeasured ∧
      compactGP X.toPointedMeasured Y.toPointedMeasured =
        compactGP Y.toPointedMeasured X.toPointedMeasured ∧
      compactGP X.toPointedMeasured Z.toPointedMeasured ≤
        compactGP X.toPointedMeasured Y.toPointedMeasured +
          compactGP Y.toPointedMeasured Z.toPointedMeasured ∧
      (compactGP X.toPointedMeasured Y.toPointedMeasured = 0 ↔
        RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) := by
  intro X Y Z
  refine ⟨CompactMeasuredComparison.compactGP_nonneg X Y, compact_gp_symm X Y,
    compact_gp_triangle X Y Z, ?_, compact_gp_zero_of_support_isometry X Y⟩
  intro h
  exact (compact_ghp_eq_zero_iff (compactSupported X) (compactSupported Y)).mp
    (compact_ghp_support_zero_of_compact_gp_zero X Y h)

end WP.V5.MeasuredGeometry.Classical
