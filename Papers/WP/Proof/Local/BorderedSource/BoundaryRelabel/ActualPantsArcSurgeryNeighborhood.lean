import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsCrossingArc
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeReturningSpine
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeConnectingSpine
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation

/-! A genuine crossing arc and its incident old cuffs have an actual
collared surgery neighborhood avoiding all spectator cuffs. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.RootedGeodesics
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.SupportRelativeCandidate
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.External.ShortRegularNeighborhoodGeometry WP.Critical.ShortConfiguration

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}

set_option maxHeartbeats 1500000 in
-- Both ribbon constructions use the same actual native projection and the same closed arc.
/-- Thicken the literal incident cuffs and their genuine arc in the
original surface. The collared neighborhood stays disjoint from every
other actual original cuff. -/
theorem actual_pants_crossing_arc_has_collared_surgery_neighborhood
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (a : PSLAxis R.val)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (s t : ℝ) (hst : s < t) (hShort : t < s + a.period) (i j : Fin (pantsDimension g n))
    (h₀ : projection R.val (a.axis s) ∈ curveTrace (D.axis i))
    (h₁ : projection R.val (a.axis t) ∈ curveTrace (D.axis j))
    (hInterior : MapsTo (projection R.val ∘ a.axis) (Ioo s t) (surfaceCutComplement D.axis)) :
    let C := actualReferencePantsCut R l P D
    let π := OrbitSurface.projection l.group
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface l.group)) (U : NeighborhoodData N),
      N.support = Classes.trace l.group (C.classes i) ∪ Classes.trace l.group (C.classes j) ∪
        (fun u => π (a.axis u)) '' Icc s t ∧
      NeighborhoodSpineCollars U ∧ Fintype.card (U.rotation.BoundaryCycle N) ≤ 3 ∧
      ∀ k, k ≠ i → k ≠ j → Disjoint U.region (Classes.trace l.group (C.classes k)) := by
  classical
  intro C π
  let I := Fin (pantsDimension g n)
  let K := (Finset.univ.filter fun k : I => k ≠ i ∧ k ≠ j).image C.classes
  let O := (cutTrace l.group K)ᶜ
  have hO : IsOpen O := (cutTrace_compact l.group K).isClosed.isOpen_compl
  let e := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l
  let f := projection R.val ∘ a.axis
  let b : ℝ → ℍ := fun u => a.axis (s+u)
  let A := (fun u => π (a.axis u)) '' Icc s t
  let T (k : I) := Classes.trace l.group (C.classes k)
  have hTrace (k : I) : e '' T k = curveTrace (D.axis k) := by
    change e '' Classes.trace l.group (C.classes k) = _
    rw [C.class_eq,Classes.trace_classOf,image_image]
    rfl
  have hProj (u : ℝ) (k : I) : π (a.axis u) ∈ T k ↔ f u ∈ curveTrace (D.axis k) := by
    rw [←hTrace]
    exact e.injective.mem_set_image.symm
  have hArc : (π ∘ b) '' Icc 0 (t-s) = A := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨s+u,⟨by linarith [hu.1],by linarith [hu.2]⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨u-s,⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
      change π (a.axis (s+(u-s))) = π (a.axis u)
      rw [show s+(u-s) = u by ring]
  have hIso : Isometry b := a.isometry.comp (isometry_add_left s)
  have hPer : Function.Periodic f a.period := by
    intro u
    change projection R.val (a.axis (u+a.period)) = projection R.val (a.axis u)
    rw [←a.translates]
    exact projection_smul R.val a.deck _
  have hInj : InjOn (π ∘ b) (Icc 0 (t-s)) := by
    intro x hx y hy hxy
    have hx' : x ∈ Icc 0 a.period := ⟨hx.1,by linarith [hx.2]⟩
    have hy' : y ∈ Icc 0 a.period := ⟨hy.1,by linarith [hy.2]⟩
    rcases periodic_shift_closed_fibers a.period_pos hPer ha s x y hx' hy'
        (congrArg e hxy) with h | h | h
    · exact h
    · linarith [h.2,hy.2]
    · linarith [h.1,hx.2]
  have hB₀ : π (b 0) ∈ T i := by
    change π (a.axis (s+0)) ∈ T i
    rw [add_zero]
    exact (hProj s i).mpr h₀
  have hB₁ : π (b (t-s)) ∈ T j := by
    change π (a.axis (s+(t-s))) ∈ T j
    rw [show s+(t-s) = t by ring]
    exact (hProj t j).mpr h₁
  have hAway (u : ℝ) (hu : u ∈ Ioo 0 (t-s)) (k : I) : π (b u) ∉ T k := by
    intro hm
    have hr : s+u ∈ Ioo s t := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    exact hInterior hr k ((hProj (s+u) k).mp hm)
  have hSub : T i ∪ T j ∪ A ⊆ O := by
    intro x hx hK
    obtain ⟨k,hk,hxk⟩ := hK
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    have hu₀ := (Finset.mem_filter.mp hu).2
    rcases hx with (hx | hx) | ⟨v,hv,rfl⟩
    · exact Set.disjoint_left.mp (C.disjoint i u hu₀.1.symm) hx hxk
    · exact Set.disjoint_left.mp (C.disjoint j u hu₀.2.symm) hx hxk
    · rcases eq_or_lt_of_le hv.1 with hv' | hv'
      · subst v
        exact Set.disjoint_left.mp (C.disjoint i u hu₀.1.symm) ((hProj s i).mpr h₀) hxk
      · rcases eq_or_lt_of_le hv.2 with hv'' | hv''
        · subst v
          exact Set.disjoint_left.mp (C.disjoint j u hu₀.2.symm) ((hProj t j).mpr h₁) hxk
        · exact hInterior ⟨hv',hv''⟩ u ((hProj v u).mp hxk)
  have hClose (U : Set (OrbitSurface l.group)) (hU : U ⊆ O) (k : I) (hki : k ≠ i) (hkj : k ≠ j) :
      Disjoint U (T k) := by
    apply Set.disjoint_left.mpr
    intro x hx hXT
    exact hU hx ⟨C.classes k,Finset.mem_image.mpr ⟨k,by simp [hki,hkj],rfl⟩,hXT⟩
  by_cases h : i = j
  · subst j
    have hSub' : T i ∪ (π ∘ b) '' Icc 0 (t-s) ⊆ O := by
      rw [hArc]
      simpa only [union_self] using hSub
    obtain ⟨N,U,hN,hU,hCol,_,hCount,_⟩ := moving_edge_returning_arc_collared_neighborhood
      l.group (C.classes i) (C.simple i) b hIso (t-s) (sub_pos.mpr hst) hInj
      hB₀ hB₁ (fun u hu => hAway u hu i) O hO hSub'
    have hN' : N.support = T i ∪ (π ∘ b) '' Icc 0 (t-s) := hN
    rw [hArc] at hN'
    exact ⟨N,U,by simpa only [union_self] using hN',hCol,hCount,hClose U.region hU⟩
  · have hSub' : T i ∪ T j ∪ (π ∘ b) '' Icc 0 (t-s) ⊆ O := by rwa [hArc]
    obtain ⟨N,U,hN,hU,hCol,hCount,_⟩ := moving_edge_connecting_arc_collared_neighborhood
      l.group (C.classes i) (C.classes j) (C.simple i) (C.simple j) (C.disjoint i j h)
      b hIso (t-s) (sub_pos.mpr hst) hInj hB₀ hB₁
      (fun u hu hMem => hMem.elim (hAway u hu i) (hAway u hu j)) O hO hSub'
    have hN' : N.support = T i ∪ T j ∪ (π ∘ b) '' Icc 0 (t-s) := hN
    rw [hArc] at hN'
    exact ⟨N,U,hN',hCol,hCount,hClose U.region hU⟩

end WP.V5.BoundaryRelabelProposal
