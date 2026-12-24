import Papers.WP.Proof.Local.OriginalTurnGrid

/-! Uniform label error from the physical signed clock to continuous rotation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot
open OrdinaryOffspring.MarkedSpatialShape
open StarFactor ChildLaw NativeLawClosure

def signedClose (v : ℝ) (t : FiniteTree) : Prop :=
  ∀ s : I, |signedPath t.1.numLeaves t s - signedValue t.1.numLeaves t s| ≤ v

theorem loopRead_signed {v : ℝ} {t : FiniteTree} (h : signedClose v t) (s : I) :
    |loopRead (signedPath t.1.numLeaves t) s - signedValue t.1.numLeaves t s| ≤ 3 * v := by
  let f := signedPath t.1.numLeaves t
  obtain ⟨h0,h1⟩ := signedValue_ends t.1.numLeaves t
  have hF : |f 1 - f 0| ≤ 2 * v := by
    have he := h 1
    have hg := h 0
    rw [h1] at he
    rw [h0,abs_sub_comm] at hg
    exact (abs_sub_le _ 0 _).trans ((add_le_add he hg).trans (by linarith))
  have hb : |(s : ℝ) * (f 1 - f 0)| ≤ 2 * v := by
    rw [abs_mul,abs_of_nonneg s.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) s.property.2).trans hF
  have he : |loopRead f s - f s| ≤ 2 * v := by
    unfold loopRead
    rwa [sub_right_comm,sub_self,zero_sub,abs_neg]
  exact (abs_sub_le _ (f s) _).trans ((add_le_add he (h s)).trans (by linarith))

theorem turnRead_approx {t : FiniteTree} (ht : StrictAdmissible 0 t.1 t.2)
    (k : ℕ) (r : PhysicalContourRank t)
    (hr : afterLeafSuccessorsVertices t.1 k (physicalContourIndexedDart t r).1 = .inl ())
    {v : ℝ} (h : signedClose v t) (s : I) :
    ∃ w : I, dist w s ≤ (t.1.numLeaves : ℝ)⁻¹ ∧
      |signedValue t.1.numLeaves (physicalLeafReroot t k) s -
        turnRead (contourGridPhase r) (signedPath t.1.numLeaves t) w| ≤ 6 * v := by
  let i := signedIndex (physicalLeafReroot t k) s
  refine ⟨contourGridPhase i,?_,?_⟩
  · have he := signedStart_near (physicalLeafReroot t k) s
    rwa [show (physicalLeafReroot t k).1.numLeaves = t.1.numLeaves from
      afterLeafSuccessors_numLeaves _ _] at he
  rw [signedValue_reroot _ t ht k r hr s,turnRead,
    loopRead_phase _ (physicalLeafReroot_grid_phase t k r i),abs_sub_comm]
  have h₁ := loopRead_signed h (contourGridPhase (physicalLeafRerootOldRank t k r i))
  have h₂ := loopRead_signed h (contourGridPhase r)
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

end WP.V5.Brownian.BC.SelectedChildJoint
