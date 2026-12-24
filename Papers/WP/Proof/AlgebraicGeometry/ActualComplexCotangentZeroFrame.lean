import Papers.WP.Proof.AlgebraicGeometry.ActualComplexCotangentGermExtension

/-! Extension of compatible values along a marked divisor on any stable-curve atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces


variable {g n d N : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}
    (R : P.Pairs) (p : Fin n) (u : Cutoff P) (i : Index Y)


variable {R} {L : OpenComplexLineFrames (realDiagram R)} (s : OpenLineSection L)

def coordinate (x : Model d) := s.coord i ((complexify d).symm x)

structure ZeroFrame (p : Fin n) where
  value : Index Y → Model d → ℂ
  live : ∀ i x, x ∈ (P i).coordinates.domain → coordinate i s x = 0 → value i x ≠ 0
  transform : ∀ {i j} {x y}, x ∈ (P i).coordinates.domain → y ∈ (P j).coordinates.domain →
    coordinate i s x = 0 → ∀ a : P.curve i x ⟶ P.curve j y,
      scalarOf a p * value i x = value j y
  regular : ∀ i x, x ∈ (P i).coordinates.domain → coordinate i s x = 0 →
    ∃ W ∈ 𝓝 x, ∃ f : Model d → ℂ, ContDiffOn ℝ ∞ f W ∧
      ∀ y ∈ W, coordinate i s y = 0 → f y = value i y

theorem coordinate_continuous :
    ContinuousOn (coordinate i s) (P i).coordinates.domain := by
  refine (s.smooth i).continuousOn.comp (complexify d).symm.continuous.continuousOn ?_
  intro x hx
  change complexify d ((complexify d).symm x) ∈ (P i).coordinates.domain
  rwa [(complexify d).apply_symm_apply]

variable [∀ i, LocallyOfFiniteType (Y i).ground]

theorem coordinate_zero {i j : Index Y} {x y : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (hz : coordinate i s x = 0) (a : P.curve i x ⟶ P.curve j y) :
    coordinate j s y = 0 := by
  let e := complexify d
  have h₁ : e.symm x ∈ (realDiagram R).chart i := by
    change e (e.symm x) ∈ (P i).coordinates.domain
    rwa [e.apply_symm_apply]
  have h₂ : e.symm y ∈ (realDiagram R).chart j := by
    change e (e.symm y) ∈ (P j).coordinates.domain
    rwa [e.apply_symm_apply]
  have h : Nonempty (realCurve R i ⟨e.symm x,h₁⟩ ⟶ realCurve R j ⟨e.symm y,h₂⟩) := by
    change Nonempty (P.curve i (e (e.symm x)) ⟶ P.curve j (e (e.symm y)))
    rw [e.apply_symm_apply,e.apply_symm_apply]
    exact ⟨a⟩
  obtain ⟨b,rfl,rfl,hb,he⟩ := (real_overlap_iff R _ _ _ _).mp h
  change s.coord b.j (e.symm y) = 0
  change (realDiagram R).arrow b (e.symm x) = e.symm y at he
  rw [← he]
  exact (s.transform b _ hb).symm.trans (mul_eq_zero_of_right _ hz)

variable {s p} (T : ZeroFrame s p)

theorem ZeroFrame.extend (U : FiniteCover P N) :
    ∃ t : OpenLineSection (markedLine R p), ∀ i x, x ∈ (realDiagram R).chart i →
      s.coord i x = 0 → t.coord i x = T.value i (complexify d x) := by
  choose c hc he using fun k : Fin N => extend_on_support (U.piece k)
    (coordinate (U.piece k).target s) (T.value (U.piece k).target)
    (coordinate_continuous _ s) (fun x hx => T.regular _ x ((U.piece k).inside hx))
  refine ⟨averaged R p U c (fun k => (hc k).contDiffOn),?_⟩
  intro i x hx hz
  have h : coordinate i s (complexify d x) = 0 := by
    rwa [coordinate,(complexify d).symm_apply_apply]
  apply average_preserves R p U c hx
  intro k t
  have hy := (U.piece k).inside t.1.property
  exact (T.transform hx hy h t.2).trans
    (he k _ t.1.property (coordinate_zero s hx hy h t.2)).symm

include T in
theorem ZeroFrame.alongZeros (U : FiniteCover P N) :
    Nonempty (SectionAlongZeros s (markedLine R p)) := by
  obtain ⟨t,ht⟩ := T.extend U
  refine ⟨along s t ?_⟩
  intro i x hx
  by_cases h : s.coord i x = 0
  · right
    rw [ht i x hx h]
    apply T.live _ _ hx
    rwa [coordinate,(complexify d).symm_apply_apply]
  exact Or.inl h

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
