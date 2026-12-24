import Papers.WP.Proof.Local.TwoRootPositiveSource.RootCaps
import Papers.WP.Proof.Combinatorics.SkeletonSeries.Sides

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairHistogram
open WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PositivePairSource WP.V5.Stage1.SkeletonSeries
variable {n r k1 k2:ℕ}(p:SlotPattern (k1+k2))
 (e:Fin r≃Fin (Fintype.card p.Edge))

/-- The complete TWO original root half-side inventories have their
prescribed separate degrees; no genus/cusp allocation enters this fact. -/
theorem first_degree:(twoRootSkeleton p e).degree (selectedRoots p 0)=k1:=by
  change Fintype.card (CarrierSide ((twoRootSkeleton p e).cutData (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)) (selectedRoots p 0))=k1
  simpa only [Fintype.card_fin] using Fintype.card_congr
    (independentFirstLab p e (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)).symm

theorem second_degree:(twoRootSkeleton p e).degree (selectedRoots p 1)=k2:=by
  change Fintype.card (CarrierSide ((twoRootSkeleton p e).cutData (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)) (selectedRoots p 1))=k2
  simpa only [Fintype.card_fin] using Fintype.card_congr
    (independentSecondLab p e (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)).symm

variable (h:Fin (Fintype.card (Vertex p)+1)→ℕ)
 (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)
 (st:∀v,WP.Stable (h v) ((twoRootSkeleton p e).degree v+a v))

include st in
theorem first_stable:WP.Stable (h (selectedRoots p 0)) (a (selectedRoots p 0)+k1):=by
  simpa only [first_degree,Nat.add_comm] using st (selectedRoots p 0)

include st in
theorem second_stable:WP.Stable (h (selectedRoots p 1)) (a (selectedRoots p 1)+k2):=by
  simpa only [second_degree,Nat.add_comm] using st (selectedRoots p 1)

include st in
/-- Pointwise stability of every original child follows from the SAME
cusp histogram, not merely its total number. -/
theorem actual_histogram_stable
    (cs:Fin n→Fin (Fintype.card (Vertex p)+1))(ha:cutCuspHistogram cs=a):
    ∀v,WP.Stable (((twoRootSkeleton p e).cutData h cs).genus v)
      (((twoRootSkeleton p e).cutData h cs).boundaryCount v):=by
  intro v
  apply (stable_iff (twoRootSkeleton p e) h cs v).mpr
  rw [ha]
  exact st v

end WP.V5.Stage1.PairHistogram
