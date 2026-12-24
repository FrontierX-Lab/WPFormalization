import Papers.WP.Proof.Local.BallBorel.BallMap
import Papers.WP.Proof.Geometry.ActualCuspClassAreaBoundary
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! The actual primitive cusp holonomy at an original depth horocycle can
be recorded in the same bounded displacement window as the cap waist. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane MatrixGroups _root_.Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.BallBorel
open WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.FreeLoops
local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface

/-- The same actual cusp class determines a primitive parabolic element in
`Q_(2R+2e)` whenever its true depth-`e` horocycle meets the root `R`-ball. -/
theorem actual_cusp_holonomy_in_window (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C : QuotientClassicalGeometry) (R e : ℝ) (he : 0<e) (hquarter : e<1/4)
    (c : ParabolicCuspClass l.group) (x : Old l.group)
    (hx : x∈frontier (cuspClassRegionAt l.group e c))
    (hR : quotientDistance Γ (root Γ) (liftForward Γ l x) ≤ R) :
    ∃ b : l.group,
      let δ : l.group := (cuspClassPrimitive l.group c).val
      let γ := b*δ*b⁻¹
      ((l.equivalence γ : Deck Γ) : PSL2) ∈ primitiveWindow Γ.val.group (2*R+2*e) ∧
      |Matrix.trace (γ : SL(2,ℝ)).val|=2 := by
  let δ : l.group := (cuspClassPrimitive l.group c).val
  have hδ : δ∈primitiveParabolics l.group := (cuspClassPrimitive l.group c).property
  let P := cuspClassFrame l.group c
  let q := cuspClassShift l.group c
  have hform := cuspClassFrame_form l.group c
  have hq := cuspClassShift_ne_zero l.group c
  rw [cuspClassRegionAt_representative,frontier_cuspRegion l.group δ hδ P q hform hq e he hquarter,
    range_actualHorocycle l.group δ P q hform hq e he] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [liftForward_projection] at hR
  obtain ⟨z,hz,hDist⟩ := exists_cover_ball_lift C Γ R (projection Γ y) hR
  obtain ⟨d,hd⟩ := (projection_eq_iff Γ y z).mp hz.symm
  let b := l.equivalence.symm d
  let γ := b*δ*b⁻¹
  let a : PSL2 := l.equivalence γ
  have hB : (b : SL(2,ℝ)) • y=z := by
    have h := WP.V5.Stage1.CoherentLift.lift_action (Deck Γ) l b y
    have hh : (b : SL(2,ℝ)) • y=(d : PSL2) • y := by
      simpa only [b,MulEquiv.apply_symm_apply] using h.symm
    exact hh.trans hd
  have hTrans : a • z=(b : SL(2,ℝ)) • ((δ : SL(2,ℝ)) • y) := by
    rw [←hB,WP.V5.Stage1.CoherentLift.lift_action (Deck Γ) l γ]
    simp only [γ,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul]
  have hPrim := primitive_of_conjugate b δ hδ.2.2
  refine ⟨b,⟨⟨⟨(l.equivalence γ).property,?_,?_⟩,?_⟩,?_⟩⟩
  · change a≠1
    intro hOne
    apply hPrim 1 2 (by decide)
    rw [one_pow]
    apply l.equivalence.injective
    rw [map_one]
    exact Subtype.ext hOne.symm
  · intro a' ha' m hm hEq
    have hE : l.equivalence (l.equivalence.symm ⟨a',ha'⟩ ^ m) = l.equivalence γ := by
      rw [map_pow,MulEquiv.apply_symm_apply]
      exact Subtype.ext hEq
    exact hPrim (l.equivalence.symm ⟨a',ha'⟩) m hm (l.equivalence.injective hE)
  · change dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ 2*R+2*e
    have hE : dist z (a • z)=2*e := by rw [hTrans,←hB,dist_smul]; exact hy
    have hLast : dist (a • z) (a • UpperHalfPlane.I) ≤ R := by
      rw [dist_smul,dist_comm]
      exact hDist
    linarith [dist_triangle UpperHalfPlane.I z (a • UpperHalfPlane.I),
      dist_triangle z (a • z) (a • UpperHalfPlane.I)]
  · change |Matrix.trace ((b : SL(2,ℝ))*(δ : SL(2,ℝ))*(b : SL(2,ℝ))⁻¹).val|=2
    rw [WP.Geometry.HyperbolicModel.Axial.trace_conjugate]
    exact hδ.2.1

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
