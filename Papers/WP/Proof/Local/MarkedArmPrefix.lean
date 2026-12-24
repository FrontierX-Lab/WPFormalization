import Papers.WP.Proof.Local.MarkedArmCost
import Papers.WP.Proof.Local.MarkedSpatialOrder

/-! The common ancestor is an actual rank address, including coincident vertices. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem Reaches.take {s : MarkedSpatialShape} {p : List Slot}
    (h : Reaches s p) (i : ℕ) : Reaches s (p.take i) := by
  induction h generalizing i with
  | here => simp [Reaches.here]
  | next j _ ih =>
    cases i with
    | zero => exact Reaches.here _
    | succ i => exact Reaches.next j (ih i)

theorem rank_take {s : MarkedSpatialShape} {u : List ℕ} (h : u ∈ s.cylinder.rankPaths)
    (i : ℕ) : u.take i ∈ s.cylinder.rankPaths := by
  obtain ⟨p,hp,rfl⟩ := (reaches_iff_address _ _).mp h
  exact (reaches_iff_address _ _).mpr ⟨_,hp.take i,List.map_take⟩

def fork (u v : List ℕ) := u.take (shared u v)

theorem fork_comm (u v : List ℕ) : fork u v = fork v u := by
  unfold fork
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons i u ih =>
    cases v with
    | nil => rfl
    | cons j v =>
      by_cases h : i = j
      · subst j
        simp [shared,ih v]
      simp [shared,h,Ne.symm h]

theorem fork_prefix (u v : List ℕ) : fork u v <+: u := List.take_prefix _ _

theorem fork_length (u v : List ℕ) : (fork u v).length = shared u v := by
  rw [fork,List.length_take,min_eq_left (shared_left _ _)]

theorem rank_fork {s : MarkedSpatialShape} {u : List ℕ} (h : u ∈ s.cylinder.rankPaths)
    (v : List ℕ) : fork u v ∈ s.cylinder.rankPaths := rank_take h _

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
