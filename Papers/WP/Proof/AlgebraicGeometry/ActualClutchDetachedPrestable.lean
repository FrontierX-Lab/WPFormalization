import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedDisjoint
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedMarkRestriction

/-! The residual pointed prestable family after removing a one-pointed genus-one tail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open WP.Geometry.NodeIntersection WP.Geometry.NodeBranchFinite

local notation:max "pt " R:max => Spec (CommRingCat.of R)



variable {S X : Scheme.{0}} {g n : ℕ}
    (s : S ⟶ pt ℂ) (E : StableMarkedCurveFamily S 1 1)
    (D : StableMarkedCurveFamily S (g + 1) n)
    {p : X ⟶ S} {a : S ⟶ X} {i : X ⟶ D.prestable.curve}
    {j : E.prestable.curve ⟶ D.prestable.curve}
    [IsClosedImmersion i] [IsClosedImmersion j]
    [IsReduced D.prestable.curve] [LocallyOfFinitePresentation i]
    (hg : 0 < g)
    (ha : a ≫ p = 𝟙 _) (hi : i ≫ D.prestable.projection = p)
    (hj : j ≫ D.prestable.projection = E.prestable.projection)
    (h : IsPullback a (E.prestable.marks 0) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (b : Fin n → (S ⟶ X)) (hb : ∀ t, b t ≫ i = D.prestable.marks t)

set_option maxHeartbeats 1000000 in
-- Test genus and smoothness on all field fibres, including residue fields.
def prestable : PointedPrestableFamily S g (n + 1) := by
  let _ : Flat D.prestable.projection := D.prestable.flat
  let _ : GeometricallyReduced D.prestable.projection := D.prestable.reduced
  let _ : GeometricallyConnected D.prestable.projection := D.prestable.connected
  let _ : IsProper D.prestable.projection := D.prestable.proper
  let _ : LocallyOfFinitePresentation D.prestable.projection := D.prestable.lfp
  let _ : LocallyOfFinitePresentation p := hi ▸
    inferInstanceAs (LocallyOfFinitePresentation (i ≫ D.prestable.projection))
  let _ : IsProper p := hi ▸ inferInstanceAs (IsProper (i ≫ D.prestable.projection))
  have hg' : Flat p ∧ GeometricallyReduced p ∧ GeometricallyConnected p := by
    obtain ⟨u,hu,_,hu'⟩ := retract ha (E.prestable.section_eq 0) hi hj h hc
    exact geometric hi hu' hu
  let _ : Flat p := hg'.1
  let _ : GeometricallyReduced p := hg'.2.1
  let _ : GeometricallyConnected p := hg'.2.2
  have hr (t : Fin n) (x : S) : i (b t x) = D.prestable.marks t x :=
    congrArg (fun f => f x) (hb t)
  have hd (t : Fin n) : Disjoint (Set.range (D.prestable.marks t)) (Set.range j) := by
    apply avoids_tail s E D hg ha hi hj h hc t
    rintro _ ⟨x,rfl⟩
    exact ⟨_,hr t x⟩
  have hm (t : Fin n) : Disjoint (Set.range (b t)) (Set.range a) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨z,hz⟩
    exact Set.disjoint_left.mp (hd t) (Set.mem_range_self x)
      ⟨E.prestable.marks 0 z, (congrArg (fun f => f z) h.w.symm).trans
        ((congrArg i hz).trans (hr t x))⟩
  refine {
    curve := X
    projection := p
    proper := inferInstance
    flat := inferInstance
    lfp := inferInstance
    connected := inferInstance
    reduced := inferInstance
    geometricFibres := fun K _ y => (fibres s E D hg ha hi hj h hc K y).1.some
    marks := Fin.snoc b a
    section_eq := ?_
    disjoint := ?_
    smoothMarks := ?_ }
  · refine Fin.lastCases ?_ (fun t => ?_)
    · rw [Fin.snoc_last,ha]
    rw [Fin.snoc_castSucc,← hi,← Category.assoc,hb,D.prestable.section_eq]
  · intro t u htu
    cases t using Fin.lastCases <;> cases u using Fin.lastCases
    · exact (htu rfl).elim
    · rw [Fin.snoc_last, Fin.snoc_castSucc]
      exact (hm _).symm
    · rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact hm _
    · rename_i v w
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,rfl⟩ ⟨z,hz⟩
      exact Set.disjoint_left.mp (D.prestable.disjoint
        (show v ≠ w from fun e => htu (congrArg Fin.castSucc e)))
          (Set.mem_range_self x) ⟨z,(hr w z).symm.trans ((congrArg i hz).trans (hr v x))⟩
  · refine Fin.lastCases ?_ (fun t => ?_)
    · rw [Fin.snoc_last]
      exact neighbourhood ha (fun K _ y => (fibres s E D hg ha hi hj h hc K y).2)
    rw [Fin.snoc_castSucc]
    exact restrict hi hc (hb t) (hd t) (D.prestable.smoothMarks t)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
