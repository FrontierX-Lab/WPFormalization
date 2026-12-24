import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Source

/-! Every original label in a finite actual primitive catalogue has finitely
many self/mutual crossing parameters. This is qualitative, without a length
uniformity bound and without assuming any member simple. -/
noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.FinitePrimitive
open Set WP.V5.Local WP.V5.Local.Joint WP.External.HyperbolicPacking
variable (S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u,v} S)
    {r : ℕ} (γ : Fin r → C.Primitive)

def familyCrossingParameters (i : Fin r) : Set ℝ :=
  PrimitiveNetwork.sourceCrossingParameters S C (γ i) ∪
    ⋃ j : Fin r, if i = j then ∅ else Prod.fst '' sourceIntersectionParameters S C (γ i) (γ j)

/-- Original labels and all original full-period self/mutual contacts are
retained. No desired finite network or intersection-count bound is a premise. -/
theorem familyCrossingParameters_finite (hc : S.domain = univ)
    (l : SL2Lift (sourceDeck S)) (hinj : Function.Injective γ) (i : Fin r) :
    (familyCrossingParameters S C γ i).Finite := by
  apply (PrimitiveNetwork.sourceCrossingParameters_finite S C hc l (γ i)).union
  apply Set.finite_iUnion
  intro j
  split_ifs with hij
  · exact Set.finite_empty
  · exact (sourceIntersectionParameters_finite S C hc l (γ i) (γ j)
      (fun he => hij (hinj he))).image Prod.fst

/-- Every genuine self or mutual contact contributes its ORIGINAL first
parameter. Equal indices/parameters are excluded only as a trivial contact. -/
theorem contact_mem_familyCrossingParameters {i j : Fin r} {s t : ℝ}
    (hs : s ∈ Ico 0 (C.length (γ i))) (ht : t ∈ Ico 0 (C.length (γ j)))
    (hneq : i ≠ j ∨ s ≠ t)
    (he : S.project ((C.representative (γ i)).axis s) =
      S.project ((C.representative (γ j)).axis t)) :
    s ∈ familyCrossingParameters S C γ i := by
  by_cases hij : i = j
  · subst j
    exact Or.inl ((PrimitiveNetwork.mem_sourceCrossingParameters S C (γ i) s).mpr
      ⟨hs, t, ht, hneq.resolve_left (not_not.mpr rfl), he⟩)
  · apply Or.inr
    exact mem_iUnion.mpr ⟨j, by
      rw [ite_eq_right hij]
      exact ⟨(s, t), ⟨hs, ht, he⟩, rfl⟩⟩

theorem familyCrossingParameters_mem_period (i : Fin r) {s : ℝ}
    (hs : s ∈ familyCrossingParameters S C γ i) : s ∈ Ico 0 (C.length (γ i)) := by
  rcases hs with hs | hs
  · exact ((PrimitiveNetwork.mem_sourceCrossingParameters S C (γ i) s).mp hs).1
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hs
    split_ifs at hj with hij
    · exact hj.elim
    · obtain ⟨p, hp, rfl⟩ := hj
      exact hp.1

end WP.V5.Stage1.FinitePrimitive
