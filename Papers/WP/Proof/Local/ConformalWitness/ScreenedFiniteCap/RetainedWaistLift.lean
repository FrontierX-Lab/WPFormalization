import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ClosedUnitCusp
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspDepth
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DisjointCuspLifts
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SideWindows

/-! The retained lift is the actual closed side with all standard open
cusp tails removed. Its connectedness and root orbit belong to the same
side group used in the bounded holonomy reconstruction. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel
open WP.V5.Stage1 WP.V5.Local.Factorial WP.V5.Local.WindowGroup WP.V5.Local.AxisIntersection
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- The inherited cap at depth t, on the original lifted points. -/
def waistRetainedLift (p : WaistSideRoot) (t : ℝ) : Set ℍ :=
  closure (waistLiftSide p) \ {z | groupDeepCusp (waistSideGroup p) z t}

private theorem inFrame_smul_conj (P : SL(2, ℝ)) {Γ : Subgroup SL(2, ℝ)}
    (a b : Γ) :
    inFrame ((a : SL(2, ℝ)) * P) ((a * b * a⁻¹ : Γ) : SL(2, ℝ)) = inFrame P b := by
  simp only [inFrame, Subgroup.coe_mul, Subgroup.coe_inv]
  group

/-- Removing precisely the original cusp tails leaves the true lift
connected, including the original waist and truncation horocycles. -/
theorem waistRetainedLift_preconnected (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2) (t : ℝ) (ht : 0 ≤ t) :
    IsPreconnected (waistRetainedLift p t) := by
  classical
  let H := waistSideGroup p
  let lH := waistSideInheritedLift p l
  let Γ := lH.group
  let : DiscreteTopology Γ := CoherentLift.lift_discrete (Deck H) lH
  let := CoherentLift.native_free_of_torsionFree (Deck H) H.property.2
  let : IsCancelSMul Γ ℍ := CoherentLift.lift_free (Deck H) lH
  obtain ⟨g, P, hClass, hFrame, hDepth⟩ := groupDeepCusp_iff_standard_horoballs H lH
  let J := ParabolicCuspClass Γ × Γ
  let F (j : J) := (j.2 : SL(2, ℝ)) * P j.1
  let B (j : J) := framedOpenHoroball (F j) t
  have hTail : {z | groupDeepCusp H z t} = ⋃ j, B j := by
    ext z
    change groupDeepCusp H z t ↔ z ∈ ⋃ j, B j
    rw [hDepth]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨c, hc⟩
      rw [← image_framedOpenHoroball_eq_period Γ (P c) t (g c).val (hFrame c)] at hc
      have hz : z ∈ OrbitSurface.projection Γ ⁻¹'
          (OrbitSurface.projection Γ '' framedOpenHoroball (P c) t) := hc
      rw [preimage_projection_image_framedOpenHoroball] at hz
      obtain ⟨b, hb⟩ := mem_iUnion.mp hz
      exact ⟨(c, b), hb⟩
    · rintro ⟨⟨c, b⟩, hb⟩
      refine ⟨c, ?_⟩
      rw [← image_framedOpenHoroball_eq_period Γ (P c) t (g c).val (hFrame c)]
      change z ∈ OrbitSurface.projection Γ ⁻¹'
          (OrbitSurface.projection Γ '' framedOpenHoroball (P c) t)
      rw [preimage_projection_image_framedOpenHoroball]
      exact mem_iUnion.mpr ⟨b, hb⟩
  have hSub (j : J) : closure (B j) ⊆ closure (waistLiftSide p) := by
    let b : Γ := j.2 * (g j.1).val * j.2⁻¹
    have hb : inFrame (F j) (b : SL(2, ℝ)) = unipotent 1 ∨
        inFrame (F j) (b : SL(2, ℝ)) = -unipotent 1 := by
      change inFrame ((j.2 : SL(2, ℝ)) * P j.1) ((j.2 * (g j.1).val * j.2⁻¹ : Γ) : SL(2, ℝ)) = _ ∨ _
      rw [inFrame_smul_conj]
      exact hFrame j.1
    exact (closed_standard_cusp_subset_waistLiftSide p l hSimple b (F j) t ht hb).trans subset_closure
  have hEqDis (u v : J) : B u = B v ∨ Disjoint (B u) (B v) := by
    rcases u with ⟨c, a⟩
    rcases v with ⟨d, b⟩
    by_cases hh : c = d
    · subst d
      exact same_standard_cusp_lifts_eq_or_disjoint Γ (P c) (g c) t ht (hFrame c) a b
    · right
      refine distinct_standard_cusp_lifts_disjoint Γ (P c) (P d) (g c) (g d) t ht
        (hFrame c) (hFrame d) ?_ a b
      intro hConj
      apply hh
      rw [← hClass c, ← hClass d]
      exact (parabolicCuspClass_eq_iff Γ (g c) (g d)).mpr hConj
  let I := range B
  let pick (i : I) := i.property.choose
  let W (i : I) := F (pick i)
  have hRep (i : I) : framedOpenHoroball (W i) t = i.val := i.property.choose_spec
  have hUnion : (⋃ i, framedOpenHoroball (W i) t) = ⋃ j, B j := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨pick i, hi⟩
    · rintro ⟨j, hj⟩
      refine ⟨⟨B j, mem_range_self j⟩, ?_⟩
      rwa [hRep]
  have hDis : Pairwise fun i j => Disjoint (framedOpenHoroball (W i) t) (framedOpenHoroball (W j) t) := by
    intro i j hij
    rcases hEqDis (pick i) (pick j) with he | hd
    · exact (hij (Subtype.ext ((hRep i).symm.trans (he.trans (hRep j))))).elim
    · exact hd
  have hC : IsPreconnected (closure (waistLiftSide p)) := isPreconnected_connectedComponentIn.closure
  unfold waistRetainedLift
  rw [hTail, ← hUnion]
  exact retained_horoball_lift_preconnected W (fun _ => t) _ hC hDis (fun i => hSub (pick i))

/-- The root and its entire actual side orbit belong to the true retained
lift when the original root lies outside the deleted open cusps. -/
theorem waistRetainedLift_root_orbit (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (t : ℝ) (hDepth : ¬waistSideDeepCusp p t) :
    p.val.2 ∈ waistRetainedLift p t ∧
      ∀ a : Deck (waistSideGroup p), (a : PSL2) • p.val.2 ∈ waistRetainedLift p t := by
  let H := waistSideGroup p
  let lH := waistSideInheritedLift p l
  let x := p.val.2
  obtain ⟨g, P, hClass, hFrame, hR⟩ := groupDeepCusp_iff_standard_horoballs H lH
  refine ⟨⟨subset_closure (mem_connectedComponentIn p.property.2.2), hDepth⟩, fun a => ?_⟩
  have ha := ((mem_waistSideStabilizer_iff p (a : PSL2)).mp a.property).2
  have haSide : (a : PSL2) • x ∈ waistLiftSide p :=
    (clearWaistChord_iff_lift_component p.val.1.1 p.val.1.2 p.property.2.1 _ _).mp ha
  refine ⟨subset_closure haSide, ?_⟩
  change ¬groupDeepCusp H ((a : PSL2) • x) t
  change ¬groupDeepCusp H x t at hDepth
  rw [hR] at hDepth ⊢
  let b := lH.equivalence.symm a
  have hb : (a : PSL2) • x = (b : SL(2, ℝ)) • x := by
    have h := CoherentLift.lift_action (Deck H) lH b x
    simpa only [b, MulEquiv.apply_symm_apply] using h
  rw [hb]
  change OrbitSurface.projection lH.group (b • x) ∉ _
  rwa [OrbitSurface.projection_smul lH.group b x]

/-- The one bounded ambient holonomy window recovers the entire actual
side group once each genuine truncated cap has the required bound.
Connectedness and the orbit property are proved from these same real collars. -/
theorem waistSideGroup_eq_of_bounded_standard_caps {Γ Δ : SurfaceGroup}
    (n m : ℕ) (hWindow : actualFullWindow Γ m = actualFullWindow Δ m)
    (a : PSL2) (x z : ℍ)
    (hΓ : a ∈ Γ.val.group ∧ IsAxial a ∧ x ∉ translatedAxis Γ a)
    (hΔ : a ∈ Δ.val.group ∧ IsAxial a ∧ x ∉ translatedAxis Δ a)
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ))
    (hSimpleΓ : hasSimpleWaistTrace Γ a) (hSimpleΔ : hasSimpleWaistTrace Δ a)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P) (hTrans : ∀ t, a • f t = f (t + P))
    (R₀ R : ℝ) (hz : z ∈ axisSet a) (hzR : dist UpperHalfPlane.I z ≤ R₀)
    (hxR : dist UpperHalfPlane.I x ≤ R)
    (hnm : n ≤ m) (hBudget : R₀ + (R + n) + P ≤ m)
    (D ε t : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) (ht : 0 ≤ t)
    (hn : 2 * (dist UpperHalfPlane.I x + (D + ε)) ≤ n) :
    let p : WaistSideRoot := ⟨((Γ, a), x), hΓ⟩
    let q : WaistSideRoot := ⟨((Δ, a), x), hΔ⟩
    let G := waistSideGroup p
    let H := waistSideGroup q
    ¬waistSideDeepCusp p t → ¬waistSideDeepCusp q t →
      (∀ y ∈ waistRetainedLift p t, quotientDistance G (projection G y) (projection G x) ≤ D) →
      (∀ y ∈ waistRetainedLift q t, quotientDistance H (projection H y) (projection H x) ≤ D) → G = H := by
  let p : WaistSideRoot := ⟨((Γ, a), x), hΓ⟩
  let q : WaistSideRoot := ⟨((Δ, a), x), hΔ⟩
  dsimp only
  intro hp hq hpD hqD
  obtain ⟨hxP, hpOrbit⟩ := waistRetainedLift_root_orbit p lΓ t hp
  obtain ⟨hxQ, hqOrbit⟩ := waistRetainedLift_root_orbit q lΔ t hq
  exact waistSideGroup_eq_of_bounded_retained_lifts n m hWindow a x z hΓ hΔ f hf P hP hTrans
    R₀ R hz hzR hxR hnm hBudget D ε hD hε hn (waistRetainedLift p t) (waistRetainedLift q t)
    (waistRetainedLift_preconnected p lΓ hSimpleΓ t ht)
    (waistRetainedLift_preconnected q lΔ hSimpleΔ t ht) hxP hxQ hpOrbit hqOrbit hpD hqD

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
