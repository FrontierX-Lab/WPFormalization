import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistSideStabilizer
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistAxisWindow
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RootKleinBall
import Papers.WP.Proof.Local.FullWindowSupport.Realizable

/-! The actual side group can be recovered from one ambient holonomy
window as soon as the retained connected lift has bounded distance from
the orbit of its marked root. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WindowGroup
open WP.V5.Local.Factorial WP.V5.Local.BallBorel WP.V5.Local.WindowSupport WP.V5.Local.WordGraphBorel WP.Geometry.HyperbolicDirichlet

/-- On the same retained connected lifted region, a bound on distance in
the actual quotient implies generation by a single ordinary displacement
window based at the reference frame. -/
theorem rootWindow_generates_of_bounded_connected_lift
    (Γ : SurfaceGroup) (x : ℍ) (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε)
    (E : Set ℍ) (hE : IsPreconnected E) (hx : x ∈ E)
    (hOrbit : ∀ g : Deck Γ, (g : PSL2) • x ∈ E)
    (hDist : ∀ y ∈ E, quotientDistance Γ (projection Γ y) (projection Γ x) ≤ D) :
    Subgroup.closure ((Γ.val.group : Set PSL2) ∩ window (2 * (dist UpperHalfPlane.I x + (D + ε)))) =
      Γ.val.group := by
  let R := D + ε
  have hR : 0 < R := add_pos_of_nonneg_of_pos hD hε
  let K := Subgroup.closure ((Γ.val.group : Set PSL2) ∩ window (2 * (dist UpperHalfPlane.I x + R)))
  let U := ⋃ g : {g : Deck Γ // (g : PSL2) ∈ K}, ball (((g.val : Deck Γ) : PSL2) • x) R
  let V := ⋃ g : {g : Deck Γ // (g : PSL2) ∉ K}, ball (((g.val : Deck Γ) : PSL2) • x) R
  have hNear (g h : Deck Γ) (y : ℍ) (hg : y ∈ ball ((g : PSL2) • x) R)
      (hh : y ∈ ball ((h : PSL2) • x) R) (hgK : (g : PSL2) ∈ K) : (h : PSL2) ∈ K := by
    let a : PSL2 := (g : PSL2)⁻¹ * (h : PSL2)
    have haΓ : a ∈ Γ.val.group := Γ.val.group.mul_mem (Γ.val.group.inv_mem g.property) h.property
    have hd : dist x (a • x) = dist ((g : PSL2) • x) ((h : PSL2) • x) := by
      rw [← (isometry_smul ℍ (g : PSL2)).dist_eq, ← mul_smul]
      have he : (g : PSL2) * a = h := by dsimp only [a]; group
      rw [he]
    have hxD : dist x (a • x) < 2 * R := by
      rw [hd]
      have hgD : dist ((g : PSL2) • x) y < R := by rw [dist_comm]; exact hg
      exact (dist_triangle _ y _).trans_lt (by linarith only [hgD, mem_ball.mp hh])
    have haWindow : a ∈ window (2 * (dist UpperHalfPlane.I x + R)) := by
      change dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ 2 * (dist UpperHalfPlane.I x + R)
      have he : dist (a • x) (a • UpperHalfPlane.I) = dist UpperHalfPlane.I x := by
        rw [(isometry_smul ℍ a).dist_eq, dist_comm]
      linarith only [dist_triangle UpperHalfPlane.I x (a • UpperHalfPlane.I),
        dist_triangle x (a • x) (a • UpperHalfPlane.I), hxD, he]
    have haK : a ∈ K := Subgroup.subset_closure ⟨haΓ, haWindow⟩
    have hEq : (g : PSL2) * a = h := by dsimp only [a]; group
    exact hEq ▸ K.mul_mem hgK haK
  have hDis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro y hyU hyV
    obtain ⟨g, hg⟩ := mem_iUnion.mp hyU
    obtain ⟨h, hh⟩ := mem_iUnion.mp hyV
    exact h.property (hNear g.val h.val y hg hh g.property)
  have hCover : E ⊆ U ∪ V := by
    intro y hy
    have hyD : Metric.infDist y (MulAction.orbit (Deck Γ) x) < R :=
      (hDist y hy).trans_lt (lt_add_of_pos_right D hε)
    obtain ⟨z, hz, hzy⟩ := (Metric.infDist_lt_iff ⟨x, MulAction.mem_orbit_self x⟩).mp hyD
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hz
    by_cases hg : (g : PSL2) ∈ K
    · exact Or.inl (mem_iUnion.mpr ⟨⟨g, hg⟩, hzy⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨g, hg⟩, hzy⟩)
  have hxU : x ∈ U := by
    refine mem_iUnion.mpr ⟨⟨1, K.one_mem⟩, ?_⟩
    simpa only [Subgroup.coe_one, one_smul] using (mem_ball_self hR : x ∈ ball x R)
  have hAll : E ⊆ U := hE.subset_left_of_subset_union (isOpen_iUnion fun _ => isOpen_ball)
    (isOpen_iUnion fun _ => isOpen_ball) hDis hCover ⟨x, hx, hxU⟩
  apply le_antisymm ((Subgroup.closure_le Γ.val.group).mpr inter_subset_left)
  intro g hg
  let a : Deck Γ := ⟨g, hg⟩
  obtain ⟨b, hb⟩ := mem_iUnion.mp (hAll (hOrbit a))
  exact hNear b.val a (g • x) hb (mem_ball_self hR) b.property

/-- With the actual axis and root budgets, the side stabilizer's smaller
window is determined by the same genuine ambient deck window. -/
theorem waistSideGroup_windows_agree {Γ Δ : SurfaceGroup}
    (n m : ℕ) (hWindow : actualFullWindow Γ m = actualFullWindow Δ m)
    (a : PSL2) (x z : ℍ)
    (hΓ : a ∈ Γ.val.group ∧ IsAxial a ∧ x ∉ translatedAxis Γ a)
    (hΔ : a ∈ Δ.val.group ∧ IsAxial a ∧ x ∉ translatedAxis Δ a)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P) (hTrans : ∀ t, a • f t = f (t + P))
    (R₀ R : ℝ) (hz : z ∈ axisSet a) (hzR : dist UpperHalfPlane.I z ≤ R₀)
    (hxR : dist UpperHalfPlane.I x ≤ R)
    (hn : n ≤ m) (hBudget : R₀ + (R + n) + P ≤ m) :
    actualFullWindow (waistSideGroup ⟨((Γ, a), x), hΓ⟩) n =
      actualFullWindow (waistSideGroup ⟨((Δ, a), x), hΔ⟩) n := by
  have hAtoms : (actualFullWindow (waistSideGroup ⟨((Γ, a), x), hΓ⟩) n).atoms =
      (actualFullWindow (waistSideGroup ⟨((Δ, a), x), hΔ⟩) n).atoms := by
    apply Finset.ext
    intro g
    simp only [mem_actualFullWindow]
    by_cases hd : displacement g ≤ n
    · have hgM : displacement g ≤ m := hd.trans (by exact_mod_cast hn)
      have hgEq : g ∈ Γ.val.group ↔ g ∈ Δ.val.group := by
        have h := Finset.ext_iff.mp (congrArg Configuration.atoms hWindow) g
        simpa only [mem_actualFullWindow, hgM, and_true] using h
      have hDist : dist UpperHalfPlane.I (g • x) ≤ R + n := by
        have h := dist_triangle UpperHalfPlane.I (g • UpperHalfPlane.I) (g • x)
        rw [(isometry_smul ℍ g).dist_eq] at h
        have hd' : dist UpperHalfPlane.I (g • UpperHalfPlane.I) ≤ n := hd
        exact h.trans (by simpa only [add_comm] using add_le_add hd' hxR)
      have hClear : clearWaistChord Γ a x (g • x) ↔ clearWaistChord Δ a x (g • x) := by
        unfold clearWaistChord
        exact forall_congr' fun t => not_congr
          (translatedAxis_agrees_of_fullWindow m hWindow a hΓ.1 hΔ.1 f hf P hP hTrans
            R₀ (R + n) z (kleinSegment x (g • x) t) hz hzR
            (kleinSegment_in_rootBall (R + n) x (g • x)
              (hxR.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))) hDist t) hBudget)
      simp only [hd, and_true]
      rw [show (waistSideGroup ⟨((Γ, a), x), hΓ⟩).val.group =
          waistSideStabilizer ⟨((Γ, a), x), hΓ⟩ from rfl,
        show (waistSideGroup ⟨((Δ, a), x), hΔ⟩).val.group =
          waistSideStabilizer ⟨((Δ, a), x), hΔ⟩ from rfl,
        mem_waistSideStabilizer_iff, mem_waistSideStabilizer_iff]
      exact and_congr hgEq hClear
    · simp only [hd, and_false]
  exact congrArg Configuration.mk hAtoms

/-- A bounded connected retained lift generates its actual full side group
in the explicitly budgeted root window. This returns the whole group,
including its parabolic powers. -/
theorem generated_fullWindow_of_bounded_retained_lift
    (Γ : SurfaceGroup) (n : ℕ) (x : ℍ) (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε)
    (E : Set ℍ) (hE : IsPreconnected E) (hx : x ∈ E)
    (hOrbit : ∀ g : Deck Γ, (g : PSL2) • x ∈ E)
    (hDist : ∀ y ∈ E, quotientDistance Γ (projection Γ y) (projection Γ x) ≤ D)
    (hn : 2 * (dist UpperHalfPlane.I x + (D + ε)) ≤ n) :
    generatedGroup (actualFullWindow Γ n) = Γ.val.group := by
  apply le_antisymm (generated_full_window_le Γ n)
  rw [← rootWindow_generates_of_bounded_connected_lift Γ x D ε hD hε E hE hx hOrbit hDist]
  apply Subgroup.closure_mono
  intro g hg
  exact (mem_actualFullWindow Γ n g).mpr ⟨hg.1, (show displacement g ≤ _ from hg.2).trans hn⟩

/-- When each retained lift has its connected bounded-diameter geometry,
the one finite ambient window recovers the entire actual side subgroup. -/
theorem waistSideGroup_eq_of_bounded_retained_lifts {Γ Δ : SurfaceGroup}
    (n m : ℕ) (hWindow : actualFullWindow Γ m = actualFullWindow Δ m)
    (a : PSL2) (x z : ℍ)
    (hΓ : a ∈ Γ.val.group ∧ IsAxial a ∧ x ∉ translatedAxis Γ a)
    (hΔ : a ∈ Δ.val.group ∧ IsAxial a ∧ x ∉ translatedAxis Δ a)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P) (hTrans : ∀ t, a • f t = f (t + P))
    (R₀ R : ℝ) (hz : z ∈ axisSet a) (hzR : dist UpperHalfPlane.I z ≤ R₀)
    (hxR : dist UpperHalfPlane.I x ≤ R)
    (hnm : n ≤ m) (hBudget : R₀ + (R + n) + P ≤ m)
    (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) (hn : 2 * (dist UpperHalfPlane.I x + (D + ε)) ≤ n) :
    let G := waistSideGroup ⟨((Γ, a), x), hΓ⟩
    let H := waistSideGroup ⟨((Δ, a), x), hΔ⟩
    ∀ E F : Set ℍ, IsPreconnected E → IsPreconnected F → x ∈ E → x ∈ F →
      (∀ g : Deck G, (g : PSL2) • x ∈ E) →
      (∀ h : Deck H, (h : PSL2) • x ∈ F) →
      (∀ y ∈ E, quotientDistance G (projection G y) (projection G x) ≤ D) →
      (∀ y ∈ F, quotientDistance H (projection H y) (projection H x) ≤ D) → G = H := by
  let G := waistSideGroup ⟨((Γ, a), x), hΓ⟩
  let H := waistSideGroup ⟨((Δ, a), x), hΔ⟩
  dsimp only
  intro E F hE hF hxE hxF hGE hHF hED hFD
  have hG := generated_fullWindow_of_bounded_retained_lift G n x D ε hD hε E hE hxE hGE hED hn
  have hH := generated_fullWindow_of_bounded_retained_lift H n x D ε hD hε F hF hxF hHF hFD hn
  have hSmall := waistSideGroup_windows_agree n m hWindow a x z hΓ hΔ f hf P hP hTrans R₀ R
    hz hzR hxR hnm hBudget
  apply Subtype.ext
  apply states_eq_of_groups_eq
  exact hG.symm.trans ((congrArg generatedGroup hSmall).trans hH)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
