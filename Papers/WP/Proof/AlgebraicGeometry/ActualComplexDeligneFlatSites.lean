import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSiteBump

/-! Flatten the marked cotangent metric simultaneously near finitely many geometric orbits. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

open Moving.FibreIntegral.Relative

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {i j : Index Y} {x y : Model d}
    [∀ i, LocallyOfFiniteType (Y i).ground] {l : Fin n}
    (m : Hermitian.Metric (line R l)) (u : Cutoff P)

namespace LogCorrection

omit [∀ i, LocallyOfFiniteType (Y i).ground] in
theorem meeting (R : P.Pairs) (s : Site P) (u : Cutoff P)
    (he : u.target = s.chart) (h : ∀ᶠ w in 𝓝 s.coord, u.weight w = 1) :
    Nonempty (Fibre R s.chart u.target s.coord u.support) := by
  have hx : s.coord ∈ u.support := u.supported _ (h.self_of_nhds ▸ one_ne_zero)
  have ha : P.curve s.chart s.coord ⟶ P.curve u.target s.coord := by
    rw [he]
    exact 𝟙 _
  exact ⟨toFibre R s.inside u.inside ⟨⟨s.coord,hx⟩,ha⟩⟩

include m in
theorem flat_sites (V : Finset (Site P)) :
    ∃ m' : Hermitian.Metric (line R l), ∀ s ∈ V, FlatNear m' s.chart s.coord := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨m,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert s V _ ih =>
    obtain ⟨m₀,hm⟩ := ih
    obtain ⟨b,hb,hp,hs⟩ := site_bump R s (insert s V)
    let A (t : Site P) := Fibre R t.chart b.target t.coord b.support
    have plateau (t : Site P) (ht : t ∈ insert s V) (a : A t) :
        ∀ᶠ w in 𝓝 a.val.1, b.weight w = 1 := by
      rw [hs t ht a]
      exact hp
    have hn := meeting R s b hb hp
    have hpos : 0 < mass R b s.chart s.coord := by
      let _ := fibre_finite R s.inside b.compact b.inside
      let _ := Fintype.ofFinite (A s)
      rw [plateau_mass b (plateau s (Finset.mem_insert_self _ _))]
      exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hn)
    let c := (mass R b s.chart s.coord)⁻¹
    refine ⟨corrected m₀ b c,?_⟩
    intro t ht
    by_cases h : Nonempty (A t)
    · refine plateau_flat m₀ b t.inside c (plateau t ht) ?_
      obtain ⟨a⟩ := h
      obtain ⟨e,_⟩ := exists_iso_of_point t.inside (b.inside a.property.1)
        a.property.2.1 a.property.2.2
      have heq := mass_invariant R b t.inside (b.inside a.property.1) e
      rw [hs t ht a,hb] at heq
      rw [heq]
      exact inv_mul_cancel₀ hpos.ne'
    have ht' : t ∈ V := (Finset.mem_insert.mp ht).resolve_left fun e => h (e.symm ▸ hn)
    exact untouched m₀ b t.inside c (hm t ht') (fun a => h ⟨a⟩)

end LogCorrection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
