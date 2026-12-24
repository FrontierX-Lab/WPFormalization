import Papers.WP.Proof.Geometry.ActualUnitCuspProjectedAnchors

/-! Finite Borel partition weights for the original projected compact
window. Each original area point is assigned by its actual vertical foot. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicModel hiding OrbitSurface
open WP.V5.MeasuredGeometry

private def firstAccepted {n : ℕ} (s : Fin (n+1) → Bool) : Fin (n+1) :=
  if hs : (Finset.univ.filter (fun i => s i = true)).Nonempty then
    (Finset.univ.filter (fun i => s i = true)).min' hs
  else 0

private theorem firstAccepted_accepts {n : ℕ} (s : Fin (n+1) → Bool) (hs : ∃ i, s i = true) :
    s (firstAccepted s) = true := by
  have h : (Finset.univ.filter (fun i => s i = true)).Nonempty := by
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  rw [firstAccepted,dite_eq_left h]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2

private theorem measurable_bool_test {Z : Type*} [MeasurableSpace Z] {p : Z → Prop}
    [DecidablePred p] (hp : MeasurableSet {x | p x}) : Measurable (fun x => decide (p x)) := by
  let f (x : Z) : Bool := if p x then true else false
  have hf : Measurable f := Measurable.ite hp measurable_const measurable_const
  have he (x : Z) : decide (p x) = f x := by
    by_cases h : p x <;> simp [f,h]
  exact (funext he).symm ▸ hf

local instance quantizationDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance quantizationFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

private abbrev QuantizationOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface

open WP.Geometry.HyperbolicModel.OrbitSurface in
/-- The finite assignment on the old anchors partitions exactly the
original absolute projected area, with no density or boundary exception. -/
theorem measurable_projectedUnitWindow_anchor_weights {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (T : ∀ a, QuantizationOrbitSurface (l a).group → QuantizationOrbitSurface (l a).group)
    (hT : ∀ a, Measurable (T a))
    (hC : ∀ a, IsClosed (range (T a)))
    (hLocal : ∀ a, IsLocallyFiniteMeasure ((area (l a).group).map (T a)))
    (hDist : Measurable (fun q : A × ℍ × ℍ => dist
      (T q.1 (projection (l q.1).group q.2.1)) (projection (l q.1).group q.2.2)))
    (root : A → ℍ) (hRootMeas : Measurable root) (R : ℝ≥0) (ε : ℝ) {n : ℕ} (anchor : A → Fin (n+1) → ℍ)
    (hAnchor : ∀ i, Measurable (fun a => anchor a i))
    (hCover : ∀ a x, x ∈ closedBall (projection (l a).group (root a)) (R : ℝ) →
      x ∈ range (T a) ∪ {projection (l a).group (root a)} →
      ∃ i, dist x (projection (l a).group (anchor a i)) < ε) :
    let X (a : A) := compactProjectedUnitWindow (l a).group (T a) (hC a) (hLocal a)
      (projection (l a).group (root a)) R
    ∃ (assign : ∀ a, X a → Fin (n+1)) (w : A → Measure (Fin (n+1))),
      Measurable w ∧ (∀ a, Measurable (assign a)) ∧
      (∀ a x, dist x.val (projection (l a).group (anchor a (assign a x))) < ε) ∧
      ∀ a, w a = (X a).measure.map (assign a) := by
  classical
  intro X
  let π (a : A) := projection (l a).group
  let o (a : A) := π a (root a)
  let K (a : A) := closedBall (o a) (R : ℝ) ∩ (range (T a) ∪ {o a})
  let p (a : A) := T a ∘ π a
  let s (a : A) (x : QuantizationOrbitSurface (l a).group) (i : Fin (n+1)) : Bool :=
    decide (dist x (π a (anchor a i)) < ε)
  let q (a : A) (x : QuantizationOrbitSurface (l a).group) : Fin (n+1) := firstAccepted (s a x)
  let assign (a : A) (x : X a) : Fin (n+1) := q a x.val
  have hK (a : A) : IsClosed (K a) := isClosed_closedBall.inter ((hC a).union isClosed_singleton)
  have hLabel (a : A) : Measurable (q a) := by
    apply (measurable_of_countable firstAccepted).comp
    apply Measurable.of_eval
    intro i
    have h : MeasurableSet {x : QuantizationOrbitSurface (l a).group |
        dist x (π a (anchor a i)) < ε} :=
      measurableSet_lt (continuous_id.dist continuous_const).measurable measurable_const
    exact measurable_bool_test h
  have hAss (a : A) : Measurable (assign a) := (hLabel a).comp measurable_subtype_coe
  have hNear (a : A) (x : X a) : dist x.val (π a (anchor a (assign a x))) < ε := by
    obtain ⟨i,hi⟩ := hCover a x.val x.property.1 x.property.2
    have hi' : s a x.val i = true := decide_eq_true hi
    exact of_decide_eq_true (firstAccepted_accepts (s a x.val) ⟨i,hi'⟩)
  let D (a : A) := dirichletDomain (G a)
  let B (a : A) : Set ℍ := p a ⁻¹' K a
  let w (a : A) := (((volume : Measure ℍ).restrict (D a ∩ B a)).map (q a ∘ p a))
  have hP (a : A) : Measurable (p a) := (hT a).comp (measurable_projection (l a).group)
  have hW (a : A) : w a = (X a).measure.map (assign a) := by
    change w a = (((area (l a).group).map (T a)).comap
      (Subtype.val : K a → QuantizationOrbitSurface (l a).group)).map (q a ∘ Subtype.val)
    rw [←Measure.map_map (hLabel a) measurable_subtype_coe,
      map_comap_subtype_coe (hK a).measurableSet,
      area_eq_map_restrict (l a).group (dirichletDomain_isFundamental (G a) (l a)),
      Measure.map_map (hT a) (measurable_projection (l a).group)]
    change w a = ((((volume : Measure ℍ).restrict (D a)).map (p a)).restrict (K a)).map (q a)
    rw [Measure.restrict_map (hP a) (hK a).measurableSet,
      Measure.restrict_restrict ((hK a).measurableSet.preimage (hP a)),
      Measure.map_map (hLabel a) (hP a)]
    rw [inter_comm]
  let Z := A × ℍ
  let read (i : Fin (n+1)) (x : Z) : A × ℍ × ℍ := (x.1,x.2,anchor x.1 i)
  let readRoot (x : Z) : A × ℍ × ℍ := (x.1,x.2,root x.1)
  let d (v : A × ℍ × ℍ) := dist (p v.1 v.2.1) (π v.1 v.2.2)
  have hd : Measurable d := hDist
  have hRead (i : Fin (n+1)) : Measurable (read i) :=
    measurable_fst.prodMk (measurable_snd.prodMk ((hAnchor i).comp measurable_fst))
  have hRroot : Measurable readRoot :=
    measurable_fst.prodMk (measurable_snd.prodMk (hRootMeas.comp measurable_fst))
  let lab (x : Z) := q x.1 (p x.1 x.2)
  have hLab : Measurable lab := by
    change Measurable (firstAccepted ∘ (fun x : Z => fun i => decide ((d ∘ read i) x < ε)))
    apply (measurable_of_countable firstAccepted).comp
    apply Measurable.of_eval
    intro i
    exact measurable_bool_test (measurableSet_lt (hd.comp (hRead i)) measurable_const)
  let D' : Set Z := {x | x.2 ∈ D x.1}
  let B' : Set Z := {x | (d ∘ readRoot) x ≤ (R : ℝ)}
  have hD' : MeasurableSet D' :=
    measurableSet_dirichletDomain_joint.preimage ((hG.comp measurable_fst).prodMk measurable_snd)
  have hB' : MeasurableSet B' := measurableSet_le (hd.comp hRroot) measurable_const
  refine ⟨assign,w,?_,hAss,hNear,hW⟩
  apply Measure.measurable_of_measurable_coe
  intro E hE
  let V : Set Z := lab ⁻¹' E ∩ (D' ∩ B')
  have hV : MeasurableSet V := (hLab hE).inter (hD'.inter hB')
  have hM : Measurable (fun a => (volume : Measure ℍ) (Prod.mk a ⁻¹' V)) :=
    measurable_measure_prodMk_left hV
  have he (a : A) : w a E = (volume : Measure ℍ) (Prod.mk a ⁻¹' V) := by
    rw [show w a = (((volume : Measure ℍ).restrict (D a ∩ B a)).map (q a ∘ p a)) from rfl,
      Measure.map_apply ((hLabel a).comp (hP a)) hE,
      Measure.restrict_apply (((hLabel a).comp (hP a)) hE)]
    congr 1
    ext b
    change q a (p a b) ∈ E ∧ b ∈ D a ∧ p a b ∈ K a ↔
      q a (p a b) ∈ E ∧ b ∈ D a ∧ dist (p a b) (o a) ≤ (R : ℝ)
    have hAnd : p a b ∈ range (T a) ∪ {o a} := Or.inl (mem_range_self _)
    simp only [K,mem_inter_iff,mem_closedBall,hAnd,and_true]
  exact (funext he).symm ▸ hM

end WP.V5.Spectral.ActualFilledNormal
