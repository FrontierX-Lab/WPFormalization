import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPants
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaPairPick
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! A single finite cutoff for every pair of incident degree indices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

open Finset

def cutBound (g n : ℕ) := 2 * (3*g + n + 2) + 2

theorem tuple_bound {g n : ℕ} {d : Fin n → ℕ} (hd : d ∈ WP.degreeTuples g n)
    (i : Fin n) : d i ≤ 3*g + n := by
  have h : ∑ j, d j ≤ WP.dimension g n := (mem_filter.mp hd).2
  unfold WP.dimension at h
  exact (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (h.trans (Nat.sub_le _ _))

theorem pick_cut_pair {ι : Type} (I : Finset ι) (r : ι → ℝ) (u v : ι → ℕ) (p m : ℕ)
    (hm : ∀ i ∈ I, u i + v i + 2 ≤ m)
    (f : ℝ → ℝ → ℝ) (hf : ∀ t s, f t s = ∑ i ∈ I, r i * (D (u i) t * D (v i) s)) :
    pick p (fun x => x * ∑ i ∈ I, r i * Moments.both (u i) (v i) x) =
      ∑ l ∈ range (m+1), kernelWeight l *
        ∑ k ∈ range (p+l-1), pick (p+l-2-k) (fun s => pick k (fun t => f t s)) := by
  rw [pair_sum_pick I r u v p m hm]
  have ho : OddPair f := ⟨ι,I,r,u,v,hf⟩
  refine sum_congr rfl fun l _ => ?_
  rw [← ho.extract (p+l)]
  have e : f = fun t s => ∑ i ∈ I, r i * (D (u i) t * D (v i) s) :=
    funext fun t => funext (hf t)
  rw [e]
  simp only [triangle_sum]

theorem handle_pick (g p m : ℕ) (L : List ℝ) (hb : cutBound g L.length ≤ m) :
    pick p (fun x => x * handleSum g x L) =
      ∑ l ∈ range (m+1), kernelWeight l *
        ∑ k ∈ range (p+l-1), pick (p+l-2-k) (fun s =>
          pick k (fun t => lifted g (t :: s :: L))) := by
  refine pick_cut_pair (WP.degreeTuples g (L.length+2)) (twoCoeff g L)
    (fun d => d 0) (fun d => d 1) p m ?_ _ (lifted_two g L)
  intro d hd
  have h := tuple_bound hd 0
  have k := tuple_bound hd 1
  unfold cutBound at hb
  omega

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
