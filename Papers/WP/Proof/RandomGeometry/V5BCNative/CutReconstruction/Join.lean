import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.ParentFrame

/-! Literal concatenation, with no decoder and no additional coordinate.
This will recover the original WHOLE source from the actual cut fibres. -/
noncomputable section
namespace WP.V5.Brownian.BC.CutReconstruction
open Common FixedCutProduct MeasureTheory Set

def join (n : ℕ) (p : PrefixData n) (ω : Trajectory) : Trajectory :=
  fun k => if hk : k<n then p ⟨k,hk⟩ else ω (k-n)

lemma measurable_join (n : ℕ) :
    Measurable (fun q : PrefixData n × Trajectory => join n q.1 q.2) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k<n
  · simpa only [join, dite_eq_left hk,Function.comp_def] using
      (measurable_pi_apply (⟨k,hk⟩ : Fin n)).comp measurable_fst
  · simpa only [join, dite_eq_right hk,Function.comp_def] using
      (measurable_pi_apply (k-n)).comp measurable_snd

lemma join_split (n : ℕ) (ω : Trajectory) :
    join n (takePrefix n ω) (shiftBy n ω)=ω := by
  funext k
  by_cases hk : k<n
  · rw [join,dite_eq_left hk]
    rfl
  · rw [join,dite_eq_right hk]
    change ω (k-n+n)=ω k
    rw [Nat.sub_add_cancel (Nat.le_of_not_gt hk)]

lemma join_prefix (n : ℕ) (p : PrefixData n) (ω : Trajectory) :
    takePrefix n (join n p ω)=p := by
  funext i
  exact dite_eq_left i.isLt

lemma join_future (n : ℕ) (p : PrefixData n) (ω : Trajectory) :
    shiftBy n (join n p ω)=ω := by
  funext k
  change (if hk : k+n<n then p ⟨k+n,hk⟩ else ω (k+n-n))=ω k
  rw [dite_eq_right (by omega : ¬k+n<n),Nat.add_sub_cancel]

end WP.V5.Brownian.BC.CutReconstruction
