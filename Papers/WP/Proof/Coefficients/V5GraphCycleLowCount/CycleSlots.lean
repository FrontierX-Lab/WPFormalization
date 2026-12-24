import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.ContourCensus
import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.CycleMatrix

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Finset SimpleGraph Matrix

lemma sum_zmod_val (m : ℕ) [NeZero m] (F : ℕ→ℝ) :
    (∑ j : ZMod m,F j.val)=∑ i∈range m,F i := by
  cases m with
  | zero => exact (NeZero.ne (0:ℕ) rfl).elim
  | succ n => exact Fin.sum_univ_eq_sum_range F (n+1)

variable {V : Type*} {G : SimpleGraph V} {r : V}

def contourPullback (p : G.Walk r r) [NeZero p.length] :
    EuclideanSpace ℝ V→ₗ[ℝ]EuclideanSpace ℝ (ZMod p.length) where
  toFun x := WithLp.toLp 2 (fun j => x (p.getVert j.val))
  map_add' x y := by apply PiLp.ext; intro i;rfl
  map_smul' a x := by apply PiLp.ext; intro i;rfl

lemma closed_walk_cyclic_step (p : G.Walk r r) [NeZero p.length] (j : ZMod p.length) :
    p.getVert (j+1).val=p.getVert (j.val+1) := by
  have he : (j+1).val=(j.val+1)%p.length := by
    rw [show j+1=((j.val+1:ℕ):ZMod p.length) by simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val],
      ZMod.val_natCast]
  rw [he]
  by_cases hj : j.val+1<p.length
  · rw [Nat.mod_eq_of_lt hj]
  · have hs : j.val+1=p.length := by have hh := j.val_lt;omega
    rw [hs,Nat.mod_self,Walk.getVert_zero,Walk.getVert_length]

lemma contourPullback_energy (p : G.Walk r r) [NeZero p.length] (x : EuclideanSpace ℝ V) :
    dotProduct (contourPullback p x).ofLp
      (cycleLaplacian p.length *ᵥ (contourPullback p x).ofLp)=
      ∑ i∈range p.length,(x (p.getVert (i+1))-x (p.getVert i))^2 := by
  rw [cycleLaplacian_energy]
  change (∑ j : ZMod p.length,(x (p.getVert (j+1).val)-x (p.getVert j.val))^2)=_
  simp_rw [closed_walk_cyclic_step]
  exact sum_zmod_val p.length (fun i => (x (p.getVert (i+1))-x (p.getVert i))^2)

end WP.V5.CoefficientsVolume.GraphCycleLowCount
