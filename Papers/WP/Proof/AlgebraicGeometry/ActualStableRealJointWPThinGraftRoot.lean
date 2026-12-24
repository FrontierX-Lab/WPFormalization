import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftBuild

/-! Read every small box on a single all-cusp space as an actual unweighted event. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

namespace Graft

abbrev root {g : ℕ} (hg : 3 ≤ g) (k : ℕ) : Fixed :=
  ⟨g,k,by unfold Stable; omega,0,fun _ => le_rfl⟩

open Sweep Cutting WP.Analysis.DifferentialPolynomials
variable {g n : ℕ} (hg : 3 ≤ g) (hn : 0 < n) (q : List (Fin n × ℝ))
    (hr : rectangle q) (hd : (q.map Prod.fst).Nodup)

local notation "S₀" => root hg (n + q.length)

theorem root_perm :
    (List.ofFn (S₀).L).Perm (padded (0 : Fin n → ℝ) q.length) := by
  change (List.ofFn (fun _ : Fin (n + q.length) => (0 : ℝ))).Perm
    (padded (fun _ : Fin n => (0 : ℝ)) q.length)
  rw [padded,List.ofFn_const,List.ofFn_const,List.replicate_add]

def chosen : Tests (S₀) :=
  (build hg hn q hr hd (S₀) rfl 0 (fun _ _ => rfl) (root_perm hg q)).choose

theorem chosen_spec :
    DisjointEvent (S₀) (q.map Prod.snd) (chosen hg hn q hr hd) ∧
      Evaluates (S₀) (chosen hg hn q hr hd) g q :=
  (build hg hn q hr hd (S₀) rfl 0 (fun _ _ => rfl) (root_perm hg q)).choose_spec

def simultaneous : Set (S₀).Q := event (chosen hg hn q hr hd)

theorem simultaneous_meas : MeasurableSet (simultaneous hg hn q hr hd) :=
  event_meas (regular (chosen_spec hg hn q hr hd).1).2

theorem joint_mass :
    ((S₀).ν (simultaneous hg hn q hr hd)).toReal = boxIntegral (labelMass g n) q 0 := by
  have he := (chosen_spec hg hn q hr hd).2 (profile (S₀)) 0
    (fun _ _ => rfl) (root_perm hg q)
  exact he.trans (box_actual hg hn q (fun z h => (hr z h).1) 0 (fun _ => le_rfl)).symm

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
