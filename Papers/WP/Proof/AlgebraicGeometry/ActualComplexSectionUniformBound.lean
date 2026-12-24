import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedWeight

/-! Uniform control away from zeros on all charts by finitely many compact supports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealModel d)}
    {L M : OpenComplexLineFrames C}


variable {g n N : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}
    (R : P.Pairs) [∀ i, LocallyOfFiniteType (Y i).ground]

open Set

theorem hits_support (U : FiniteCover P N) (i : Index Y) (x : RealModel d)
    (hx : x ∈ (realDiagram R).chart i) :
    ∃ (j : Fin N) (a : Arrow R), a.i = i ∧ a.j = (U.piece j).target ∧
      x ∈ (realDiagram R).overlap a ∧ (realDiagram R).arrow a x ∈ (U.piece j).realSupport := by
  obtain ⟨j, ⟨t,e⟩, _⟩ := U.covers i (complexify d x) hx
  let z := (complexify d).symm t.val
  have hz : complexify d z = t.val := (complexify d).apply_symm_apply _
  have h₁ : z ∈ (U.piece j).realSupport := by
    change complexify d z ∈ (U.piece j).support
    exact hz.symm ▸ t.property
  have h₂ : z ∈ (realDiagram R).chart (U.piece j).target := (U.piece j).inside h₁
  have he : Nonempty (realCurve R i ⟨x,hx⟩ ⟶ realCurve R (U.piece j).target ⟨z,h₂⟩) := by
    change Nonempty (P.curve i (complexify d x) ⟶ P.curve (U.piece j).target (complexify d z))
    rw [hz]
    exact ⟨e⟩
  obtain ⟨a,ha,hb,hc,hd⟩ := (real_overlap_iff R _ _ _ _).mp he
  exact ⟨j,a,ha,hb,hc,hd.symm ▸ h₁⟩

theorem uniform_bound (U : FiniteCover P N) {L M : OpenComplexLineFrames (realDiagram R)}
    (w : Weight L) (s : OpenLineSection L) (t : SectionAlongZeros s M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i x, x ∈ (realDiagram R).chart i → x ∉ t.U i → ε ≤ w.squared s i x := by
  let K := ⋃ j, w.squared s (U.piece j).target ''
    ((U.piece j).realSupport \ t.U (U.piece j).target)
  have hc : IsCompact K := isCompact_iUnion fun j =>
    ((U.piece j).compactReal.diff (t.isOpen _)).image_of_continuousOn
      ((w.smooth_sq s _).continuousOn.mono (by intro x hx; exact (U.piece j).inside hx.1))
  have mem (i : Index Y) (x : RealModel d) (hx : x ∈ (realDiagram R).chart i) (hn : x ∉ t.U i) :
      w.squared s i x ∈ K := by
    obtain ⟨j,a,ha,hb,hc',hd⟩ := hits_support R U i x hx
    have hu : x ∉ t.U a.i := ha.symm ▸ hn
    have hv := mt (t.invariant a x hc').mpr hu
    have hr := w.invariant s a x hc'
    change w.squared s a.i x = w.squared s a.j _ at hr
    change _ ∉ t.U a.j at hv
    rw [ha,hb] at hr
    rw [hb] at hv
    exact mem_iUnion.mpr ⟨j, _, ⟨hd,hv⟩, hr.symm⟩
  rcases K.eq_empty_or_nonempty with he | he
  · exact ⟨1, one_pos, fun i x hx hn => (he ▸ mem i x hx hn : _ ∈ (∅ : Set ℝ)).elim⟩
  obtain ⟨ε, hε, hm⟩ := hc.exists_isMinOn he (continuousOn_id (s := K))
  refine ⟨ε, ?_, fun i x hx hn => hm (mem i x hx hn)⟩
  obtain ⟨j, x, ⟨hx, hn⟩, rfl⟩ := mem_iUnion.mp hε
  have h : x ∈ (realDiagram R).chart (U.piece j).target := (U.piece j).inside hx
  exact w.positive_sq s h (mt (t.contains _ _ h) hn)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
