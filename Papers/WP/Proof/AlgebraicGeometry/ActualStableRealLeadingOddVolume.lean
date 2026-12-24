import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingVolume

/-! Boundary-length weighted volume in the odd divided-power basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}

def D (k : ℕ) (x : ℝ) : ℝ := x ^ (2 * k + 1) / (2 * k + 1).factorial

def block (d : List ℕ) (L : List ℝ) := (List.zipWith D d L).prod

@[simp] theorem block_cons (k : ℕ) (d : List ℕ) (x : ℝ) (L : List ℝ) :
    block (k :: d) (x :: L) = D k x * block d L := rfl

theorem block_ofFn (d : Fin n → ℕ) (L : Fin n → ℝ) :
    block (List.ofFn d) (List.ofFn L) = ∏ i, D (d i) (L i) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, block_cons, Fin.prod_univ_succ, ih]

def rows (g n : ℕ) := (WP.degreeTuples g n).image List.ofFn

theorem rows_length {d : List ℕ} (hd : d ∈ rows g n) : d.length = n := by
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hd
  exact List.length_ofFn

def W (g : ℕ) (L : List ℝ) : ℝ :=
  ∑ d ∈ rows g L.length, weight g d * block d L

theorem W_ofFn (g : ℕ) (L : Fin n → ℝ) :
    W g (List.ofFn L) = (∏ i, L i) * amplitude g L := by
  unfold W rows amplitude
  rw [List.length_ofFn, Finset.sum_image List.ofFn_injective.injOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [block_ofFn, mul_left_comm, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [D, pow_succ]
  ring

def scaled (g : ℕ) (L : Fin n → ℝ) (t : ℝ) :=
  (∏ i, L i) * ((actualWPModuliMeasure g n (fun i => t * L i) Set.univ).toReal /
    t ^ (2 * WP.dimension g n))

theorem W_limit (h : PhysicalApproximation) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Tendsto (scaled g L) atTop (𝓝 (W g (List.ofFn L))) := by
  rw [W_ofFn]
  exact (amplitude_limit h hs L hL).const_mul _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
