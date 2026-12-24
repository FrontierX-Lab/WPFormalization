import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.AmbientSideRecovery

/-! Original ambient identifications on a bounded retained cap are
already present in the reconstructed ball subgroup. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel WP.V5.Local.AxisIntersection
open WP.V5.Stage1

/-- A bounded retained point admits an actual side-deck translate at
distance at most R from the frame root. -/
theorem point_has_bounded_side_translate
    (p : WaistSideRoot) (D ε : ℝ) (hε : 0 < ε) (y : ℍ)
    (hDist : quotientDistance (waistSideGroup p) (projection (waistSideGroup p) y)
      (projection (waistSideGroup p) p.val.2) ≤ D) :
    ∃ a : Deck (waistSideGroup p),
      dist UpperHalfPlane.I ((a : PSL2) • y) ≤ dist UpperHalfPlane.I p.val.2 + (D + ε) := by
  let H := waistSideGroup p
  let x := p.val.2
  have hyNear : Metric.infDist y (MulAction.orbit (Deck H) x) < D + ε :=
    hDist.trans_lt (lt_add_of_pos_right D hε)
  obtain ⟨w, hw, hwD⟩ := (Metric.infDist_lt_iff ⟨x, MulAction.mem_orbit_self x⟩).mp hyNear
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hw
  refine ⟨g⁻¹, ?_⟩
  change dist UpperHalfPlane.I ((g : PSL2)⁻¹ • y) ≤ dist UpperHalfPlane.I x + (D + ε)
  have hd : dist x ((g : PSL2)⁻¹ • y) < D + ε := by
    rw [← (isometry_smul ℍ (g : PSL2)).dist_eq, smul_inv_smul, dist_comm]
    exact hwD
  linarith only [dist_triangle UpperHalfPlane.I x ((g : PSL2)⁻¹ • y), hd]

/-- The retained cap's literal original quotient fibres can be read from
the same short ambient window as the rest of its geometry. -/
theorem retained_waist_projection_eq_iff_ambient
    (p : WaistSideRoot) (Γ : SurfaceGroup) (hSub : p.val.1.1.val.group ≤ Γ.val.group)
    (n : ℕ) (hWindow : actualFullWindow p.val.1.1 n = actualFullWindow Γ n)
    (D ε t : ℝ) (hε : 0 < ε)
    (hBudget : 2 * (dist UpperHalfPlane.I p.val.2 + (D + ε)) ≤ n)
    (u v : ℍ) (hu : u ∈ waistRetainedLift p t) (hv : v ∈ waistRetainedLift p t)
    (hDist : ∀ y ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) y) (projection (waistSideGroup p) p.val.2) ≤ D) :
    projection p.val.1.1 u = projection p.val.1.1 v ↔ projection Γ u = projection Γ v := by
  let K := p.val.1.1
  let H := waistSideGroup p
  constructor
  · intro he
    obtain ⟨a, ha⟩ := (projection_eq_iff K _ _).mp he
    exact (projection_eq_iff Γ _ _).mpr ⟨⟨a.val, hSub a.property⟩, ha⟩
  · intro he
    obtain ⟨a, ha⟩ := (projection_eq_iff Γ _ _).mp he
    obtain ⟨b, hb⟩ := point_has_bounded_side_translate p D ε hε u (hDist u hu)
    obtain ⟨c, hc⟩ := point_has_bounded_side_translate p D ε hε v (hDist v hv)
    let d := (c : PSL2) * (a : PSL2) * (b : PSL2)⁻¹
    have hbK : (b : PSL2) ∈ K.val.group := waistSideStabilizer_le p b.property
    have hcK : (c : PSL2) ∈ K.val.group := waistSideStabilizer_le p c.property
    have hdΓ : d ∈ Γ.val.group :=
      Γ.val.group.mul_mem (Γ.val.group.mul_mem (hSub hcK) a.property) (Γ.val.group.inv_mem (hSub hbK))
    have ha' : (a : PSL2) • u = v := ha
    have hdAct : d • ((b : PSL2) • u) = (c : PSL2) • v := by
      simp only [d, mul_smul, inv_smul_smul, ha']
    have hdDisp : displacement d ≤ n := by
      have heD : dist (d • ((b : PSL2) • u)) (d • UpperHalfPlane.I) =
          dist UpperHalfPlane.I ((b : PSL2) • u) := by
        rw [(isometry_smul ℍ d).dist_eq, dist_comm]
      change dist UpperHalfPlane.I (d • UpperHalfPlane.I) ≤ n
      rw [hdAct] at heD
      linarith only [dist_triangle UpperHalfPlane.I ((c : PSL2) • v) (d • UpperHalfPlane.I),
        heD, hBudget, hb, hc]
    have hdWin := (mem_actualFullWindow Γ n d).mpr ⟨hdΓ, hdDisp⟩
    rw [← hWindow] at hdWin
    have hdK := ((mem_actualFullWindow K n d).mp hdWin).1
    have hEq : (c : PSL2)⁻¹ * d * (b : PSL2) = a := by dsimp only [d]; group
    have haK : (a : PSL2) ∈ K.val.group := hEq ▸
      K.val.group.mul_mem (K.val.group.mul_mem (K.val.group.inv_mem hcK) hdK) hbK
    exact (projection_eq_iff K _ _).mpr ⟨⟨a.val, haK⟩, ha⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
