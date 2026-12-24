import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceGeometricCoupling.Instantiation

/-! Whole-state coalescence really gives the SAME sibling angles, complete
finite side trees and both Bool orientations in the ORIGINAL recorded code. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.SourceGeometricCoupling
open Common SpineKernel StationaryPath

lemma same_recorded_future_of_full_state (x y : Trajectory) (T : ℕ)
    (h : ∀ n : ℕ, T ≤ n → x n=y n) :
    ∀ n : ℕ, T ≤ n → finiteType (x n)=finiteType (y n) ∧
      continuationType (x n)=continuationType (y n) ∧ sideTree (x n)=sideTree (y n) ∧
      (x n).1=(y n).1 ∧ stepLabelIncrement (x n)=stepLabelIncrement (y n) := by
  intro n hn
  rw [h n hn]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Incoming types are computed from the preceding record. They agree one
step later, independently of the two external initial parameters. -/
lemma same_incoming_after_one_more (θ φ : ℝ) (x y : Trajectory) (T : ℕ)
    (h : ∀ n : ℕ, T ≤ n → x n=y n) (n : ℕ) (hn : T+1 ≤ n) :
    incomingType θ x n=incomingType φ y n := by
  cases n with
  | zero => omega
  | succ k =>
    change continuationType (x k)=continuationType (y k)
    exact congrArg continuationType (h k (by omega))

theorem actual_source_same_sibling_geometric_coupling : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ (θ : SpineType) (S : ClassicalSpineSource θ),
      ∃ Q : Measure (Trajectory×Trajectory), IsProbabilityMeasure Q ∧
        Q.map Prod.fst=S.probability.map Subtype.val ∧ Q.map Prod.snd=stationaryRawLaw ∧
        ∃ T : (Trajectory×Trajectory) → ℕ, Measurable T ∧
          (∀ᵐ p ∂Q, ∀ n : ℕ, T p ≤ n → finiteType (p.1 n)=finiteType (p.2 n) ∧
            continuationType (p.1 n)=continuationType (p.2 n) ∧ sideTree (p.1 n)=sideTree (p.2 n) ∧
            (p.1 n).1=(p.2 n).1 ∧ stepLabelIncrement (p.1 n)=stepLabelIncrement (p.2 n)) ∧
          (∀ n : ℕ, Q.real {p | 2*n < T p} ≤ (1-ε)^n) := by
  obtain ⟨ε,hε,hε1,h⟩ := actual_full_source_geometric_coupling
  refine ⟨ε,hε,hε1,?_⟩
  intro θ S
  obtain ⟨Q,hQ,hfst,hsnd,T,hT,hco,hbound⟩ := h θ S
  exact ⟨Q,hQ,hfst,hsnd,T,hT,hco.mono (fun p hp => same_recorded_future_of_full_state p.1 p.2 (T p) hp),hbound⟩

end WP.V5.Brownian.BC.SourceGeometricCoupling
