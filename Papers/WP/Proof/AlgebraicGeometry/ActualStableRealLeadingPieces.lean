import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingTriangle

/-! The connected and disconnected pieces of a cut have odd polynomial expansions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}

theorem two_cuffs (g : ℕ) (L : List ℝ) :
    OddPair (fun t s => W g (t :: s :: L)) := by
  refine ⟨List ℕ, rows g (L.length + 1 + 1),
    fun d => weight g d * block d.tail.tail L, fun d => d[0]!, fun d => d[1]!, ?_⟩
  intro t s
  simp only [W, List.length_cons]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hl := rows_length hd
  match d with
  | [] => simp at hl
  | [_] => simp at hl
  | a :: b :: d =>
    simp only [List.tail_cons, block_cons, List.getElem!_cons_succ, List.getElem!_cons_zero]
    ring

theorem cross_cuffs (g h : ℕ) (L T : List ℝ) :
    OddPair (fun t s => W g (t :: L) * W h (s :: T)) := by
  let B := WP.dimension g (L.length + 1)
  let C := WP.dimension h (T.length + 1)
  refine ⟨ℕ × ℕ, (Finset.range (B + 1)) ×ˢ (Finset.range (C + 1)),
    fun ij => front g ij.1 L * front h ij.2 T, Prod.fst, Prod.snd, ?_⟩
  intro t s
  dsimp only
  rw [expand_front g B L t le_rfl, expand_front h C T s le_rfl,
    Finset.sum_mul, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

def handle (g : ℕ) (x : ℝ) (L : List ℝ) :=
  triangle x (fun t s => W (g - 1) (t :: s :: L))

def splitOff (g h : ℕ) (p : ℕ → Bool) (x : ℝ) (L : List ℝ) :=
  triangle x (fun t s =>
    W h (t :: choose p L) * W (g - h) (s :: choose (fun i => !p i) L))

theorem extract_handle (g a : ℕ) (d : List ℕ) :
    extract d (fun L => pick a (fun x => handle g x L)) =
      ∑ u ∈ Finset.range (a - 1), weight (g - 1) (u :: (a - 2 - u) :: d) := by
  let f (k : ℕ) (L : List ℝ) :=
    pick (a - 2 - k) fun s => pick k fun t => W (g - 1) (t :: s :: L)
  rw [show (fun L => pick a (fun x => handle g x L)) =
    (fun L => ∑ k ∈ Finset.range (a - 1), f k L)
    from funext fun L => (two_cuffs (g - 1) L).extract a]
  rw [extract_sum]
  exact Finset.sum_congr rfl fun u _ => extract_W (g - 1) (u :: (a - 2 - u) :: d)

theorem extract_splitOff (g h a : ℕ) (d : List ℕ) (p : ℕ → Bool) :
    extract d (fun L => pick a (fun x => splitOff g h p x L)) =
      ∑ u ∈ Finset.range (a - 1),
        weight h (u :: choose p d) *
        weight (g - h) ((a - 2 - u) :: choose (fun i => !p i) d) := by
  let f (k : ℕ) (L : List ℝ) :=
    front h k (choose p L) * front (g - h) (a - 2 - k) (choose (fun i => !p i) L)
  have H (L : List ℝ) : pick a (fun x => splitOff g h p x L) =
      ∑ k ∈ Finset.range (a - 1), f k L := by
    unfold splitOff
    rw [(cross_cuffs h (g - h) (choose p L) (choose (fun i => !p i) L)).extract]
    simp only [f, front, pick_factor, pick_const]
  rw [funext H, extract_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold f
  rw [extract_partition d p (front h u) (front (g - h) (a - 2 - u)),
    extract_front, extract_front]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
