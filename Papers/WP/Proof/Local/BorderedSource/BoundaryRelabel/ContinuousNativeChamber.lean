import Papers.WP.Proof.Local.CutTree.WallChambers
import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer
import Papers.WP.Proof.Geometry.ReflectedGeodesicCrossing
import Papers.WP.Proof.Local.T0.PSLActionGeometry

/-! A single continuous marked deck family keeps the same original cut
chambers when neither moving endpoint crosses a moving cut wall. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicBoundary

private def framedValue (P : PSL2) (z : ℍ) : ℝ := (P⁻¹ • z).re

private theorem framedValue_continuous (P : PSL2) : Continuous (framedValue P) :=
  UpperHalfPlane.continuous_re.comp (continuous_const_smul P⁻¹)

private theorem framedValue_zero_iff (P : PSL2) (z : ℍ) :
    framedValue P z = 0 ↔ z ∈ range (fun t : ℝ => P • axis t) := by
  obtain ⟨Q,hQ⟩ := QuotientGroup.mk_surjective P
  change project Q = P at hQ
  rw [← hQ]
  change (Q⁻¹ • z).re = 0 ↔ z ∈ range (conjugateAxis Q)
  exact (frame_axis_iff Q z).symm

private theorem framedSides_preconnected (P : PSL2) :
    IsPreconnected {z : ℍ | framedValue P z < 0} ∧
    IsPreconnected {z : ℍ | 0 < framedValue P z} := by
  obtain ⟨Q,hQ⟩ := QuotientGroup.mk_surjective P
  change project Q = P at hQ
  rw [← hQ]
  constructor
  · convert affine_open_side_preconnected (boundaryAxisAffine Q) using 1
    ext z
    exact (boundaryAffine_neg_iff Q z).symm
  · convert affine_open_side_preconnected (-boundaryAxisAffine Q) using 1
    ext z
    change 0 < (Q⁻¹ • z).re ↔ -(boundaryAxisAffine Q (klein z)) < 0
    rw [neg_lt_zero]
    exact (boundaryAffine_pos_iff Q z).symm

variable (Γ : SurfaceGroup) {k : ℕ} (cut : Fin k → PSLAxis Γ) (P : Fin k → PSL2)

private theorem framedCutWall_range (hP : ∀ e, range (cut e).axis = range (fun t : ℝ => P e • axis t))
    (i : Fin k) (g : Deck Γ) :
    (fun z : ℍ => (g : PSL2) • z) '' range (cut i).axis =
      range (fun t : ℝ => ((g : PSL2) * P i) • axis t) := by
  rw [hP i,← Set.range_comp]
  exact congrArg Set.range (funext fun t => (mul_smul (g : PSL2) (P i) (axis t)).symm)

private theorem framedValue_ne_zero_at_cutPoint
    (hP : ∀ e, range (cut e).axis = range (fun t : ℝ => P e • axis t))
    (x : CutPoint Γ cut) (i : Fin k) (g : Deck Γ) :
    framedValue ((g : PSL2) * P i) x.val ≠ 0 := by
  let L : LiftedWall Γ cut := ⟨_,i,g,rfl⟩
  have hL : L.val = range (fun t : ℝ => ((g : PSL2) * P i) • axis t) :=
    framedCutWall_range Γ cut P hP i g
  intro h
  exact (mem_cutOpen_iff_wallValue Γ cut x.val).mp x.property L
    ((wallValue_eq_zero_iff Γ cut L _).mpr (hL.symm ▸ (framedValue_zero_iff _ _).mp h))

/-- The actual component is determined by one designated oriented frame
for every translate of every original retained wall. -/
theorem component_eq_iff_framedWallSigns
    (hP : ∀ e, range (cut e).axis = range (fun t : ℝ => P e • axis t))
    (x y : CutPoint Γ cut) :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      ∀ (i : Fin k) (g : Deck Γ),
        (0 < framedValue ((g : PSL2) * P i) x.val ↔ 0 < framedValue ((g : PSL2) * P i) y.val) := by
  constructor
  · intro h i g
    let c := ConnectedComponents.mk x
    let f := framedValue ((g : PSL2) * P i)
    have hConn : IsPreconnected (componentRegion Γ cut c) := by
      rw [componentRegion_eq_componentIn Γ cut c x rfl]
      exact isPreconnected_connectedComponentIn
    have hX : x.val ∈ componentRegion Γ cut c := ⟨x.property,rfl⟩
    have hY : y.val ∈ componentRegion Γ cut c := ⟨y.property,h.symm⟩
    have hN (z : ℍ) (hz : z ∈ componentRegion Γ cut c) : f z ≠ 0 :=
      framedValue_ne_zero_at_cutPoint Γ cut P hP ⟨z,hz.1⟩ i g
    obtain hPos | hNeg := same_strict_sign hConn f (framedValue_continuous _).continuousOn hN _ _ hX hY
    · exact iff_of_true hPos.1 hPos.2
    · exact iff_of_false hNeg.1.not_gt hNeg.2.not_gt
  · intro h
    apply component_eq_of_wallSigns Γ cut x y
    intro L
    obtain ⟨i,g,hL⟩ := L.property
    let Q := (g : PSL2) * P i
    let f := framedValue Q
    have hLine : L.val = range (fun t : ℝ => Q • axis t) :=
      hL.trans (framedCutWall_range Γ cut P hP i g)
    have hNZ (z : ℍ) (hz : f z ≠ 0) : wallValue Γ cut L z ≠ 0 := by
      intro h0
      exact hz ((framedValue_zero_iff Q z).mpr
        (hLine ▸ (wallValue_eq_zero_iff Γ cut L z).mp h0))
    have hX := framedValue_ne_zero_at_cutPoint Γ cut P hP x i g
    have hY := framedValue_ne_zero_at_cutPoint Γ cut P hP y i g
    have hSigns := h i g
    rcases lt_or_gt_of_ne hX with hNeg | hPos
    · have hyNeg : f y.val < 0 := lt_of_le_of_ne (le_of_not_gt (hSigns.not.mp hNeg.not_gt)) hY
      obtain hp | hn := same_strict_sign (framedSides_preconnected Q).1 (wallValue Γ cut L)
        (wallValue_continuous Γ cut L).continuousOn (fun z hz => hNZ z (ne_of_lt hz))
        _ _ hNeg hyNeg
      · exact iff_of_true hp.1 hp.2
      · exact iff_of_false hn.1.not_gt hn.2.not_gt
    · have hyPos := hSigns.mp hPos
      obtain hp | hn := same_strict_sign (framedSides_preconnected Q).2 (wallValue Γ cut L)
        (wallValue_continuous Γ cut L).continuousOn (fun z hz => hNZ z (ne_of_gt hz))
        _ _ hPos hyPos
      · exact iff_of_true hp.1 hp.2
      · exact iff_of_false hn.1.not_gt hn.2.not_gt

variable {T H : Type*} [TopologicalSpace T] [PreconnectedSpace T]

/-- When every actual deck element has one continuous marked word and the
designated axes move continuously, equality of the actual cut chambers
of two moving points is independent of the parameter. -/
theorem continuous_framed_cut_component_const
    (Γ : T → SurfaceGroup) {k : ℕ} (cut : ∀ t, Fin k → PSLAxis (Γ t))
    (P : T → Fin k → PSL2) (hP : ∀ i, Continuous fun t => P t i)
    (hAxis : ∀ t i, range (cut t i).axis = range (fun z : ℝ => P t i • axis z))
    (hol : H → C(T,PSL2)) (hDeck : ∀ t, range (fun h => hol h t) = Deck (Γ t))
    (x y : T → ℍ) (hx : Continuous x) (hy : Continuous y)
    (hX : ∀ t, x t ∈ cutOpen (Γ t) (cut t)) (hY : ∀ t, y t ∈ cutOpen (Γ t) (cut t))
    (s t : T) :
    (ConnectedComponents.mk (⟨x s,hX s⟩ : CutPoint (Γ s) (cut s)) =
      ConnectedComponents.mk (⟨y s,hY s⟩ : CutPoint (Γ s) (cut s))) ↔
    (ConnectedComponents.mk (⟨x t,hX t⟩ : CutPoint (Γ t) (cut t)) =
      ConnectedComponents.mk (⟨y t,hY t⟩ : CutPoint (Γ t) (cut t))) := by
  let R (u : T) := ∀ (i : Fin k) (g : H),
    (0 < framedValue (hol g u * P u i) (x u) ↔ 0 < framedValue (hol g u * P u i) (y u))
  have hTest (u : T) :
      (ConnectedComponents.mk (⟨x u,hX u⟩ : CutPoint (Γ u) (cut u)) =
        ConnectedComponents.mk (⟨y u,hY u⟩ : CutPoint (Γ u) (cut u))) ↔ R u := by
    rw [component_eq_iff_framedWallSigns (Γ u) (cut u) (P u) (hAxis u)]
    constructor
    · intro h i g
      exact h i ⟨hol g u,by
        change hol g u ∈ (Deck (Γ u) : Set PSL2)
        rw [← hDeck u]
        exact ⟨g,rfl⟩⟩
    · intro h i g
      obtain ⟨a,ha⟩ : (g : PSL2) ∈ range (fun h => hol h u) := (hDeck u).symm ▸ g.property
      simpa only [ha] using h i a
  rw [hTest s,hTest t]
  have hValue (i : Fin k) (g : H) (z : T → ℍ) (hz : Continuous z) :
      Continuous (fun u => framedValue (hol g u * P u i) (z u)) :=
    UpperHalfPlane.continuous_re.comp ((((hol g).continuous.mul (hP i)).inv).smul hz)
  have hNZ (i : Fin k) (g : H) (z : T → ℍ) (hz : ∀ t, z t ∈ cutOpen (Γ t) (cut t))
      (u : T) : framedValue (hol g u * P u i) (z u) ≠ 0 :=
    framedValue_ne_zero_at_cutPoint (Γ u) (cut u) (P u) (hAxis u) ⟨z u,hz u⟩ i
      ⟨hol g u,by
        change hol g u ∈ (Deck (Γ u) : Set PSL2)
        rw [← hDeck u]
        exact ⟨g,rfl⟩⟩
  have hConst (i : Fin k) (g : H) (z : T → ℍ) (hz : Continuous z)
      (hZ : ∀ t, z t ∈ cutOpen (Γ t) (cut t)) :
      (0 < framedValue (hol g s * P s i) (z s)) ↔ 0 < framedValue (hol g t * P t i) (z t) := by
    obtain hp | hn := same_strict_sign isPreconnected_univ _ (hValue i g z hz).continuousOn
      (fun u _ => hNZ i g z hZ u) s t (mem_univ _) (mem_univ _)
    · exact iff_of_true hp.1 hp.2
    · exact iff_of_false hn.1.not_gt hn.2.not_gt
  constructor
  · intro h i g
    exact (hConst i g x hx hX).symm.trans ((h i g).trans (hConst i g y hy hY))
  · intro h i g
    exact (hConst i g x hx hX).trans ((h i g).trans (hConst i g y hy hY).symm)

#print axioms component_eq_iff_framedWallSigns
#print axioms continuous_framed_cut_component_const

end WP.V5.Local.CutTree
