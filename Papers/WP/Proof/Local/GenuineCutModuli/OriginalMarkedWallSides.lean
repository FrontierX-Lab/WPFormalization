import Papers.WP.Proof.Local.CutTree.NativeDualTree

/-! The actual lifted chambers and their edge incidence are recovered from
signed locations of the other original lifted walls. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.FiniteCut (same_strict_sign)

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)

/-- A different lifted geodesic lies on the positive side of the given wall. -/
def positiveOtherWall (L M : LiftedWall Γ cut) : Prop :=
  ∃ x ∈ M.val, 0 < wallValue Γ cut L x

/-- The strict side of a chamber along another wall equals the strict
side of any different wall in its actual frontier. -/
theorem positiveChamber_iff_positiveOtherWall (hs : IsSimpleCut Γ cut)
    {L M : LiftedWall Γ cut} (hLM : L ≠ M) {c : Vertex Γ cut}
    (hc : M.val ⊆ frontier (componentRegion Γ cut c)) :
    positiveChamber Γ cut L c ↔ positiveOtherWall Γ cut L M := by
  have hOff (x : ℍ) (hx : x ∈ M.val) : wallValue Γ cut L x ≠ 0 := fun he =>
    Set.disjoint_left.mp (native_lifted_walls_disjoint Γ cut hs hLM)
      ((wallValue_eq_zero_iff Γ cut L x).mp he) hx
  constructor
  · rintro ⟨y,hy,hPos⟩
    obtain ⟨a,_,ha⟩ := native_lifted_wall_isLine Γ cut M
    have hx : a 0 ∈ M.val := ha.subset (mem_range_self 0)
    have h := closure_component_wallValue_nonneg Γ cut L c hy hPos (frontier_subset_closure (hc hx))
    exact ⟨_,hx,lt_of_le_of_ne h (hOff _ hx).symm⟩
  · rintro ⟨x,hx,hPos⟩
    obtain ⟨y,hy⟩ := componentRegion_nonempty Γ cut c
    refine ⟨y,hy,?_⟩
    by_contra! hn
    have hneq := (mem_cutOpen_iff_wallValue Γ cut y).mp hy.1 L
    have h := closure_component_wallValue_nonpos Γ cut L c hy (lt_of_le_of_ne hn hneq)
      (frontier_subset_closure (hc hx))
    exact (not_lt_of_ge h) hPos

/-- The signs at all actual lifted walls determine an actual chamber. -/
theorem eq_chambers_of_positiveChamber {c d : Vertex Γ cut}
    (h : ∀ L, positiveChamber Γ cut L c ↔ positiveChamber Γ cut L d) : c = d := by
  obtain ⟨x,hx⟩ := componentRegion_nonempty Γ cut c
  obtain ⟨y,hy⟩ := componentRegion_nonempty Γ cut d
  let p : CutPoint Γ cut := ⟨x,hx.1⟩
  let q : CutPoint Γ cut := ⟨y,hy.1⟩
  have hAt (L : LiftedWall Γ cut) (w : ℍ) (v : Vertex Γ cut)
      (hw : w ∈ componentRegion Γ cut v) :
      (0 < wallValue Γ cut L w) ↔ positiveChamber Γ cut L v := by
    refine ⟨fun hpos => ⟨w,hw,hpos⟩,?_⟩
    rintro ⟨x,hx,hxpos⟩
    exact (same_wall_sign_of_component Γ cut L v hx hw).mp hxpos
  have hEq := component_eq_of_wallSigns Γ cut p q (fun L =>
    (hAt L x c hx).trans ((h L).trans (hAt L y d hy).symm))
  exact hx.2.symm.trans (hEq.trans hy.2)

/-- Both choices of actual signed sides at one lifted wall occur as
frontier chambers. -/
theorem exists_chamber_with_positiveChamber_iff (hs : IsSimpleCut Γ cut)
    (L : LiftedWall Γ cut) (p : Prop) : ∃ c,
      L.val ⊆ frontier (componentRegion Γ cut c) ∧ (positiveChamber Γ cut L c ↔ p) := by
  classical
  obtain ⟨a,b,_,hA,⟨y,hy,hY⟩,ha,hb,_⟩ := wall_two_chambers Γ cut hs L
  by_cases hp : p
  · exact ⟨a,ha,iff_of_true hA hp⟩
  · have hB : ¬ positiveChamber Γ cut L b := by
      rintro ⟨z,hz,hZ⟩
      exact hY.not_gt ((same_wall_sign_of_component Γ cut L b hz hy).mp hZ)
    exact ⟨b,hb,iff_of_false hB hp⟩

/-- With an original cut edge, every genuine upstairs chamber has an
incident wall. -/
theorem exists_incident_lifted_wall (hs : IsSimpleCut Γ cut) (i : Fin m)
    (c : Vertex Γ cut) : ∃ L : LiftedWall Γ cut, L.val ⊆ frontier (componentRegion Γ cut c) := by
  let L : LiftedWall Γ cut := ⟨range (cut i).axis,i,1,by simp⟩
  obtain ⟨a,b,hab,_,_,_⟩ := native_wall_has_adjacent_edge Γ cut hs L
  let : Nontrivial (Vertex Γ cut) := ⟨⟨a,b,hab⟩⟩
  obtain ⟨d,_,M,hM,_⟩ := (native_dualGraph_connected Γ cut hs).preconnected.exists_adj_of_nontrivial c
  exact ⟨M,hM⟩

variable (hs : IsSimpleCut Γ cut)
  (hIncident : ∀ c : Vertex Γ cut, ∃ L : LiftedWall Γ cut,
    L.val ⊆ frontier (componentRegion Γ cut c))
  (W : LiftedWall Γ cut ≃ LiftedWall Γ cut) (σ : LiftedWall Γ cut → Bool)
  (hW : ∀ (L M : LiftedWall Γ cut), L ≠ M →
    (positiveOtherWall Γ cut (W L) (W M) ↔
      if σ L then ¬ positiveOtherWall Γ cut L M else positiveOtherWall Γ cut L M))

include hs hIncident hW

private theorem exists_signed_wall_chamber (c : Vertex Γ cut) : ∃ d : Vertex Γ cut,
    ∀ L : LiftedWall Γ cut, positiveChamber Γ cut (W L) d ↔
      if σ L then ¬ positiveChamber Γ cut L c else positiveChamber Γ cut L c := by
  obtain ⟨M,hM⟩ := hIncident c
  obtain ⟨d,hd,hEq⟩ := exists_chamber_with_positiveChamber_iff Γ cut hs (W M)
    (if σ M then ¬ positiveChamber Γ cut M c else positiveChamber Γ cut M c)
  refine ⟨d,fun L => ?_⟩
  by_cases h : L = M
  · subst L
    exact hEq
  · have hL := positiveChamber_iff_positiveOtherWall Γ cut hs h hM
    have hT := positiveChamber_iff_positiveOtherWall Γ cut hs (fun he => h (W.injective he)) hd
    exact hT.trans ((hW L M h).trans (by cases σ L <;> simp [hL]))

/-- Signed wall transport extends uniquely to the actual chambers on both
sides. This keeps the genuine connected components throughout. -/
def signedLiftedWallChamberEquiv : Vertex Γ cut ≃ Vertex Γ cut := by
  let f (c : Vertex Γ cut) := (exists_signed_wall_chamber Γ cut hs hIncident W σ hW c).choose
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro c d h
    apply eq_chambers_of_positiveChamber Γ cut
    intro L
    have hc := (exists_signed_wall_chamber Γ cut hs hIncident W σ hW c).choose_spec L
    have hd := (exists_signed_wall_chamber Γ cut hs hIncident W σ hW d).choose_spec L
    have he : positiveChamber Γ cut (W L) (f c) ↔ positiveChamber Γ cut (W L) (f d) := h ▸ Iff.rfl
    have hI := hc.symm.trans (he.trans hd)
    cases hσ : σ L
    · simpa [hσ] using hI
    · have hn : ¬ positiveChamber Γ cut L c ↔ ¬ positiveChamber Γ cut L d := by
        simpa [hσ] using hI
      exact not_iff_not.mp hn
  · intro d
    have hW' (L M : LiftedWall Γ cut) (h : L ≠ M) :
        positiveOtherWall Γ cut (W.symm L) (W.symm M) ↔
          if σ (W.symm L) then ¬ positiveOtherWall Γ cut L M else positiveOtherWall Γ cut L M := by
      have he := hW (W.symm L) (W.symm M) (fun he => h (W.symm.injective he))
      cases hσ : σ (W.symm L)
      · simpa [hσ] using he.symm
      · have hN : positiveOtherWall Γ cut L M ↔ ¬ positiveOtherWall Γ cut (W.symm L) (W.symm M) := by
          simpa [hσ] using he
        simpa [hσ] using (not_congr hN).symm
    obtain ⟨c,hc⟩ := exists_signed_wall_chamber Γ cut hs hIncident W.symm (fun L => σ (W.symm L)) hW' d
    refine ⟨c,eq_chambers_of_positiveChamber Γ cut (fun L => ?_)⟩
    have he := (exists_signed_wall_chamber Γ cut hs hIncident W σ hW c).choose_spec (W.symm L)
    have he' : positiveChamber Γ cut L (f c) ↔
        if σ (W.symm L) then ¬ positiveChamber Γ cut (W.symm L) c else positiveChamber Γ cut (W.symm L) c := by
      simpa only [Equiv.apply_symm_apply] using he
    cases hσ : σ (W.symm L)
    · exact (by simpa [hσ] using he' : positiveChamber Γ cut L (f c) ↔
        positiveChamber Γ cut (W.symm L) c).trans (by simpa [hσ] using hc L)
    · have hneg : positiveChamber Γ cut L (f c) ↔ ¬ positiveChamber Γ cut (W.symm L) c := by
        simpa [hσ] using he'
      have hneg' : positiveChamber Γ cut (W.symm L) c ↔ ¬ positiveChamber Γ cut L d := by
        simpa [hσ] using hc L
      exact hneg.trans ((not_congr hneg').trans not_not)

/-- The extension preserves the prescribed side at every original lift. -/
theorem signedLiftedWallChamberEquiv_positive (c : Vertex Γ cut) (L : LiftedWall Γ cut) :
    positiveChamber Γ cut (W L) (signedLiftedWallChamberEquiv Γ cut hs hIncident W σ hW c) ↔
      if σ L then ¬ positiveChamber Γ cut L c else positiveChamber Γ cut L c :=
  (exists_signed_wall_chamber Γ cut hs hIncident W σ hW c).choose_spec L

/-- The joined sign-preserving chamber is incident to the actual image of
any actual wall of the original chamber. -/
theorem signedLiftedWallChamberEquiv_frontier (c : Vertex Γ cut) (M : LiftedWall Γ cut)
    (hM : M.val ⊆ frontier (componentRegion Γ cut c)) :
    (W M).val ⊆ frontier (componentRegion Γ cut (signedLiftedWallChamberEquiv Γ cut hs hIncident W σ hW c)) := by
  obtain ⟨d,hd,hEq⟩ := exists_chamber_with_positiveChamber_iff Γ cut hs (W M)
    (if σ M then ¬ positiveChamber Γ cut M c else positiveChamber Γ cut M c)
  have h : signedLiftedWallChamberEquiv Γ cut hs hIncident W σ hW c = d := by
    apply eq_chambers_of_positiveChamber Γ cut
    intro N
    obtain ⟨L,rfl⟩ := W.surjective N
    have hSign := signedLiftedWallChamberEquiv_positive Γ cut hs hIncident W σ hW c L
    apply hSign.trans
    by_cases hL : L = M
    · subst L
      exact hEq.symm
    · have hS := positiveChamber_iff_positiveOtherWall Γ cut hs hL hM
      have hT := positiveChamber_iff_positiveOtherWall Γ cut hs (fun he => hL (W.injective he)) hd
      exact (show (if σ L then ¬ positiveChamber Γ cut L c else positiveChamber Γ cut L c) ↔
        (if σ L then ¬ positiveOtherWall Γ cut L M else positiveOtherWall Γ cut L M) by
          cases σ L <;> simp [hS]).trans ((hW L M hL).symm.trans hT.symm)
  exact h.symm ▸ hd

end WP.V5.Local.CutTree
