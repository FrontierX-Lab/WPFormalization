import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

/-! The same complete physical axis has only the original origin and
orientation freedom in any two unit-speed parameters. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set

namespace WP.V5.BoundaryRelabelProposal

/-- Equality of the complete lifted axes fixes a signed affine change of
the actual real arclength, including its original phase. -/
theorem coincident_axes_signed_parameters {X : Type*} [MetricSpace X]
    (a b : ℝ → X) (ha : Isometry a) (hb : Isometry b) (h : range a = range b) :
    ∃ (s e : ℝ), (e = 1 ∨ e = -1) ∧ ∀ t, a t = b (s + e*t) := by
  obtain ⟨s,hs⟩ := (h ▸ mem_range_self 0 : a 0 ∈ range b)
  obtain ⟨v,hv⟩ := (h ▸ mem_range_self 1 : a 1 ∈ range b)
  have hDist (t u : ℝ) (he : b u = a t) : |u-s| = |t| := by
    rw [← Real.dist_eq,← hb.dist_eq,he,hs,ha.dist_eq,Real.dist_eq,sub_zero]
  have hV : v-s = 1 ∨ v-s = -1 := by
    simpa only [abs_one] using (abs_eq_abs.mp (hDist 1 v hv))
  rcases hV with hPos | hNeg
  · refine ⟨s,1,Or.inl rfl,fun t => ?_⟩
    obtain ⟨u,hu⟩ := (h ▸ mem_range_self t : a t ∈ range b)
    have hu₀ := congrArg (fun x : ℝ => x^2) (hDist t u hu)
    simp only [sq_abs] at hu₀
    have hu₁ : |u-v| = |t-1| := by
      rw [← Real.dist_eq,← Real.dist_eq,← hb.dist_eq,hu,hv,ha.dist_eq]
    rw [show v = s+1 by linarith] at hu₁
    have hu₁' := congrArg (fun x : ℝ => x^2) hu₁
    simp only [sq_abs] at hu₁'
    have hU : u = s + 1*t := by nlinarith only [hu₀,hu₁']
    exact hu.symm.trans (congrArg b hU)
  · refine ⟨s,-1,Or.inr rfl,fun t => ?_⟩
    obtain ⟨u,hu⟩ := (h ▸ mem_range_self t : a t ∈ range b)
    have hu₀ := congrArg (fun x : ℝ => x^2) (hDist t u hu)
    simp only [sq_abs] at hu₀
    have hu₁ : |u-v| = |t-1| := by
      rw [← Real.dist_eq,← Real.dist_eq,← hb.dist_eq,hu,hv,ha.dist_eq]
    rw [show v = s-1 by linarith] at hu₁
    have hu₁' := congrArg (fun x : ℝ => x^2) hu₁
    simp only [sq_abs] at hu₁'
    have hU : u = s + (-1)*t := by nlinarith only [hu₀,hu₁']
    exact hu.symm.trans (congrArg b hU)

/-- A prescribed real translation along one physical parameter is read
with the corresponding sign in every coincident parameter. -/
theorem coincident_axes_transport_translation {X : Type*} [MetricSpace X]
    (a b : ℝ → X) (ha : Isometry a) (hb : Isometry b) (h : range a = range b) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ (F : X → X) (u : ℝ), (∀ t, F (a t) = a (t + u)) →
        ∀ t, F (b t) = b (t + e*u) := by
  obtain ⟨s,e,he,hA⟩ := coincident_axes_signed_parameters a b ha hb h
  have hSq : e*e = 1 := by rcases he with h' | h' <;> simp [h']
  refine ⟨e,he,fun F u hF t => ?_⟩
  let v := e*(t-s)
  have hPhase : s+e*v = t := by
    dsimp only [v]
    rw [← mul_assoc,hSq,one_mul,add_sub_cancel]
  calc
    F (b t) = F (a v) := by rw [hA,hPhase]
    _ = a (v+u) := hF v
    _ = b (t+e*u) := by rw [hA,mul_add,← add_assoc,hPhase]

#print axioms coincident_axes_signed_parameters
#print axioms coincident_axes_transport_translation

end WP.V5.BoundaryRelabelProposal
