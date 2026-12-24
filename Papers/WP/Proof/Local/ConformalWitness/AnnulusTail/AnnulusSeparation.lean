import Papers.WP.Proof.Local.ConformalWitness.AnnulusTail.CylinderDictionary

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.AnnulusTail

open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry

/-- A connected actual set avoiding a closed set's frontier cannot cross from
its exterior into it. This is a proved separation lemma, not a collar field. -/
theorem preconnected_avoids_closed {X : Type*} [TopologicalSpace X]
    (S C : Set X) (hS : IsPreconnected S) (hC : IsClosed C)
    (hfront : Disjoint S (frontier C)) (hstart : (S \ C).Nonempty) : Disjoint S C := by
  have hcover : S ⊆ interior C ∪ Cᶜ := by
    intro x hx
    by_cases hxc : x ∈ C
    · left
      by_contra hi
      have hb : x ∈ frontier C := by rw [hC.frontier_eq]; exact ⟨hxc, hi⟩
      exact Set.disjoint_left.mp hfront hx hb
    · exact Or.inr hxc
  have hd : Disjoint (interior C) Cᶜ := disjoint_compl_right.mono_left interior_subset
  rcases hS.subset_or_subset isOpen_interior hC.isOpen_compl hd hcover with h | h
  · obtain ⟨x, hx, hxc⟩ := hstart
    exact False.elim (hxc (interior_subset (h hx)))
  · exact Set.disjoint_left.mpr (fun _ hs hc => h hs hc)

/-- Every point below the annulus' attaching end is outside the actual closed
tail. Uses only its PROVED closed range/frontier, original disjoint zero circle
and the annulus' literal injectivity; no compatibility is supplied as a field. -/
theorem annulus_below_avoids_end {X : Type*} [MetricSpace X]
    (f g : ClosedLoop X) (A : AnnulusBetween f g) (E : CuspEndBoundedBy g)
    (hdis : Disjoint f.trace (range E.map))
    (z : LoopCircle) (t : unitInterval) (ht : t < 1) :
    A.map (z, t) ∉ range E.map := by
  let a : unitInterval → X := fun s => A.map (z, s)
  let S : Set X := a '' Iio (1 : unitInterval)
  have hS : IsPreconnected S := isPreconnected_Iio.image a
    ((A.map.continuous.comp (by fun_prop)).continuousOn)
  have hfront : Disjoint S (frontier (range E.map)) := by
    rw [E.frontier_eq]
    apply Set.disjoint_left.mpr
    rintro x ⟨s, hs, rfl⟩ ⟨v, hv⟩
    let w := A.endReparam.symm (Quot.mk loopCircleEndpoint v)
    have he : a s = A.map (w, 1) := by
      rw [A.boundary_one]
      change a s = g.circleMap (A.endReparam (A.endReparam.symm _))
      exact hv.symm.trans ((congrArg g.circleMap
        (A.endReparam.apply_symm_apply (Quot.mk loopCircleEndpoint v))).symm)
    have hh : s = 1 := congrArg Prod.snd (A.injective he)
    exact hs.ne hh
  have hstart : (S \ range E.map).Nonempty := by
    refine ⟨A.map (z, 0), ⟨0, by change (0 : unitInterval) < 1; exact zero_lt_one, rfl⟩, ?_⟩
    rw [A.boundary_zero]
    apply Set.disjoint_left.mp hdis
    induction z using Quot.ind with
    | _ v => exact ⟨v, rfl⟩
  have h := preconnected_avoids_closed S (range E.map) hS
    E.closedEmbedding.isClosed_range hfront hstart
  exact Set.disjoint_left.mp h ⟨t, ht, rfl⟩

end WP.V5.Local.ConformalWitness.AnnulusTail
