import Papers.WP.Proof.Geometry.ActualUnitCuspProjectedCompact
import Papers.WP.Proof.Geometry.ActualUnitCuspFootBorel
import Papers.WP.Proof.Local.BallBorel.RoundedBallData

/-! Measurable finite old anchors of the original compact projected
window, with the root always retained and the geometric excess
controlled by the actual clipping depth. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel WP.V5.Stage1
open WP.V5.Local.TupleIntegral
open WP.Geometry.HyperbolicModel hiding OrbitSurface

local instance projectedAnchorDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance projectedAnchorFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

private abbrev AnchorOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface
open WP.Geometry.HyperbolicModel.OrbitSurface in
/-- Filtering a deterministic upstairs net by the actual Borel depth
covers the retained core in the exact closed window. An excluded
anchor is replaced by the marked root. -/
theorem exists_measurable_old_anchors_projectedUnitWindow {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (l : ∀ a, SL2Lift (Deck (G a)))
    (T : ∀ a, AnchorOrbitSurface (l a).group → AnchorOrbitSurface (l a).group)
    (hDepth : Measurable (fun q : A × ℍ => infDist (projection (l q.1).group q.2) (range (T q.1))))
    (root : A → ℍ) (hRootMeas : Measurable root) (R : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ anchor : A → Fin (n+1) → ℍ,
      (∀ i, Measurable (fun a => anchor a i)) ∧
      (∀ a, anchor a 0 = root a) ∧
      (∀ a i, anchor a i ∈ closedBall (root a) (R : ℝ)) ∧
      (∀ a i, anchor a i = root a ∨
        infDist (projection (l a).group (anchor a i)) (range (T a)) < ε) ∧
      ∀ a x, x ∈ closedBall (projection (l a).group (root a)) (R : ℝ) →
        x ∈ range (T a) ∪ {projection (l a).group (root a)} →
        ∃ i, dist x (projection (l a).group (anchor a i)) < ε := by
  classical
  obtain ⟨n,c,assign,hRoot,_,hNear⟩ := exists_closedBall_finite_net R hε

  let frame (a : A) := modelFrame (root a,0)
  have hFrame (a : A) : frame a • UpperHalfPlane.I = root a := modelFrame_smul_I (root a,0)
  have hFrameMeas : Measurable frame := continuous_modelFrame.measurable.comp
    (hRootMeas.prodMk measurable_const)
  let center (a : A) (i : Fin (n+1)) : ℍ := frame a • (c i).val
  have hCenterMeas (i : Fin (n+1)) : Measurable (fun a => center a i) :=
    hFrameMeas.smul measurable_const
  have hCenterZero (a : A) : center a 0 = root a := by
    change frame a • (c 0).val = root a
    rw [show (c 0).val = UpperHalfPlane.I from congrArg Subtype.val hRoot,hFrame]
  have hCenterBall (a : A) (i : Fin (n+1)) : center a i ∈ closedBall (root a) (R : ℝ) := by
    change dist (frame a • (c i).val) (root a) ≤ (R : ℝ)
    rw [←hFrame a,(isometry_smul ℍ (frame a)).dist_eq]
    exact mem_closedBall.mp (c i).property
  let δ (q : A × ℍ) := infDist (projection (l q.1).group q.2) (range (T q.1))
  have hδ : Measurable δ := hDepth
  let accept (i : Fin (n+1)) (a : A) : Prop := δ (a,center a i) < ε
  let anchor (a : A) (i : Fin (n+1)) : ℍ :=
    if accept i a then center a i else root a
  have hAcc (i : Fin (n+1)) : MeasurableSet {a | accept i a} := by
    let f (a : A) : A × ℍ := (a,center a i)
    have hf : Measurable f := measurable_id.prodMk (hCenterMeas i)
    change MeasurableSet {a | (δ ∘ f) a < ε}
    exact measurableSet_lt (hδ.comp hf) measurable_const
  have hA0 (a : A) : anchor a 0 = root a := by
    by_cases h : accept 0 a
    · exact (ite_eq_left h).trans (hCenterZero a)
    · exact ite_eq_right h
  refine ⟨n,anchor,(fun i => Measurable.ite (hAcc i) (hCenterMeas i) hRootMeas),hA0,?_,?_,?_⟩
  · intro a i
    by_cases h : accept i a
    · rw [show anchor a i = center a i from ite_eq_left h]
      exact hCenterBall a i
    · rw [show anchor a i = root a from ite_eq_right h]
      exact mem_closedBall_self R.property
  · intro a i
    by_cases h : accept i a
    · right
      rw [show anchor a i = center a i from ite_eq_left h]
      exact h
    · exact Or.inl (ite_eq_right h)
  · intro a x hx hRetained
    rcases hRetained with hCore | hAtRoot
    · rw [← image_closedBall_projection] at hx
      obtain ⟨z,hz,rfl⟩ := hx
      let t : ℍ := (frame a)⁻¹ • z
      have ht : t ∈ closedBall UpperHalfPlane.I (R : ℝ) := by
        apply mem_closedBall.mpr
        rw [←(isometry_smul ℍ (frame a)).dist_eq, hFrame a]
        change dist (frame a • ((frame a)⁻¹ • z)) (root a) ≤ (R : ℝ)
        rw [smul_inv_smul]
        exact mem_closedBall.mp hz
      let w : closedBall UpperHalfPlane.I (R : ℝ) := ⟨t,ht⟩
      let i := assign w
      have hw : dist z (center a i) < ε := by
        have he := hNear w
        change dist ((frame a)⁻¹ • z) (c i).val < ε at he
        rw [←(isometry_smul ℍ (frame a)).dist_eq,smul_inv_smul] at he
        exact he
      have hp := (dist_projection_le (l a).group z (center a i)).trans_lt hw
      have hAccepted : accept i a := (infDist_le_dist_of_mem hCore).trans_lt (by rwa [dist_comm])
      exact ⟨i,by rw [show anchor a i = center a i from ite_eq_left hAccepted]; exact hp⟩
    · refine ⟨0,?_⟩
      rw [show x = projection (l a).group (root a) from hAtRoot,hA0,dist_self]
      exact hε

end WP.V5.Spectral.ActualFilledNormal
