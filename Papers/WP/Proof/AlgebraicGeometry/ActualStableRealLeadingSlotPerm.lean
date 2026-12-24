import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStarSlots

/-! Turn an ordered chamber list into a single coordinate permutation valid for every length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

open WP.V5.GenuineChildCut WP.V5.Local.Statements
variable {S : Fixed} {i : Fin S.n} {L : List ℝ} {D : MulticurveCutData S.n r}

namespace Star

variable (B : BoundaryList S i L) (P : Star S.g i D)
variable {v : Fin D.components}

structure Listing (B : BoundaryList S i L) (P : Star S.g i D) (v : Fin D.components) where
  away : v ≠ D.cuspVertex i
  slots : List (Slot L r)
  distinct : slots.Nodup
  mem : ∀ s, s ∈ slots ↔ P.target B s = v

namespace Listing

variable {B P} (T : Listing B P v)

def numbered : Fin T.slots.length ≃ {s // P.target B s = v} := by
  let f (a : Fin T.slots.length) : {s // P.target B s = v} :=
    ⟨T.slots.get a,(T.mem _).mp (List.get_mem _ _)⟩
  apply Equiv.ofBijective f
  constructor
  · exact fun _ _ h => (List.nodup_iff_injective_get.mp T.distinct) (Subtype.mk.inj h)
  rintro ⟨s,hs⟩
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp ((T.mem _).mpr hs)
  exact ⟨a,Subtype.ext ha⟩

def rank : Fin T.slots.length ≃ Fin (D.boundaryCount v) :=
  (T.numbered.trans (P.cuffEquiv B T.away)).trans (Fintype.equivFin (D.Boundary v))

theorem weight_rank (x : PositiveLengths r) (j : Fin T.slots.length) :
    inherited D v S.L x.val (T.rank j) = weight B x (T.slots.get j) :=
  P.cuff_length B x (T.numbered j)

theorem rank_count : T.slots.length = D.boundaryCount v := by
  simpa only [Fintype.card_fin] using Fintype.card_congr T.rank

theorem reindex {X : Type} {m : ℕ} (xs : List X) (f : PositiveLengths r → Fin m → ℝ)
    (g : PositiveLengths r → X → ℝ) (q : Fin xs.length ≃ Fin m)
    (h : ∀ x j, f x (q j) = g x (xs.get j)) :
    ∃ p : Equiv.Perm (Fin m), ∀ x, List.ofFn (f x ∘ p.symm) = xs.map (g x) := by
  have he : xs.length = m := by simpa only [Fintype.card_fin] using Fintype.card_congr q
  subst m
  refine ⟨q.symm,fun x => ?_⟩
  have hu : f x ∘ q = g x ∘ xs.get := funext (h x)
  rw [Equiv.symm_symm,hu,← List.map_ofFn,List.ofFn_get]

def order : Equiv.Perm (Fin (D.boundaryCount v)) :=
  (reindex T.slots (fun x => inherited D v S.L x.val) (weight B) T.rank T.weight_rank).choose

theorem order_eq (x : PositiveLengths r) :
    List.ofFn (inherited D v S.L x.val ∘ T.order.symm) = T.slots.map (weight B x) :=
  (reindex T.slots (fun x => inherited D v S.L x.val) (weight B) T.rank T.weight_rank).choose_spec x

end Listing
end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
