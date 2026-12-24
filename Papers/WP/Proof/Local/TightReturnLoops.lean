import Papers.WP.Proof.Local.TightReturnWalk
import Papers.WP.Proof.Geometry.HyperbolicFreeLoops
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualOrientedReturningBoundaryCycles

/-! Reading a based deck transformation from each oriented boundary loop. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function unitInterval
open scoped unitInterval UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut.TightReturn
open WP.V5.Stage1.LeafNeighborhood
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.GeodesicNeighborhood
open WP.Geometry.HyperbolicModel FreeLoops

variable {Γ : Subgroup SL(2, ℝ)}
local notation "π₀" => OrbitSurface.projection Γ
local notation "Loop" => ClosedLoop (OrbitSurface Γ)

def Reads (f : Loop) (d : Γ) : Prop :=
  ∃ F : C(I, ℍ), (π₀) ∘ F = f.map ∧ F 1 = (d : SL(2, ℝ)) • F 0

theorem back {f : Loop} {d : Γ} (h : Reads f d) : Reads f.reverse d⁻¹ := by
  obtain ⟨F,hF,he⟩ := h
  refine ⟨F.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,?_,?_⟩
  · exact funext (fun t => congrFun hF (unitInterval.symm t))
  change F (unitInterval.symm 1) = (d : SL(2, ℝ))⁻¹ • F (unitInterval.symm 0)
  rw [unitInterval.symm_zero, unitInterval.symm_one, he, inv_smul_smul]

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem follow {f g : Loop} {d : Γ} (h : f.FreelyHomotopic g) (a : Reads g d) :
    Reads f d := by
  obtain ⟨F,hF,he⟩ := a
  exact exists_lift_of_freelyHomotopic Γ g f ⟨h.some.symm⟩ F hF d he

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem arms (u a : ℝ → ℍ) (hu : Continuous u) (ha : Continuous a) (L b v : ℝ)
    (q p : Γ) (hx : a 0 = u 0) (hy : a L = (q : SL(2, ℝ)) • u b)
    (hv : u v = (p : SL(2, ℝ)) • u 0)
    (h₁ : (π₀) (a L) = (π₀) (u b))
    (h₂ : (π₀) (a 0) = (π₀) (u v)) :
    let U := (π₀) ∘ u
    let A := (π₀) ∘ a
    let P := affinePhasePath A ((OrbitSurface.continuous_projection Γ).comp ha) 0 L
    let Q := affinePhasePath U ((OrbitSurface.continuous_projection Γ).comp hu) b v
    Reads (twoArmClosedLoop P (Q.cast h₁ h₂)) (q * p) := by
  intro U A P Q
  let V (t : ℝ) := (q : SL(2, ℝ)) • u t
  have hV : Continuous V := (continuous_const_smul (q : SL(2, ℝ))).comp hu
  let J := affinePhasePath a ha 0 L
  let K := (affinePhasePath V hV b v).cast hy rfl
  refine ⟨(J.trans K).toContinuousMap,?_,?_⟩
  · ext t
    change (π₀) ((J.trans K) t) = (P.trans (Q.cast h₁ h₂)) t
    by_cases ht : t.val ≤ 1/2
    · rw [Path.trans_apply, Path.trans_apply, dite_eq_left ht, dite_eq_left ht]
      rfl
    rw [Path.trans_apply, Path.trans_apply, dite_eq_right ht, dite_eq_right ht]
    exact OrbitSurface.projection_smul Γ q _
  change (J.trans K) 1 = ((q * p : Γ) : SL(2, ℝ)) • (J.trans K) 0
  rw [(J.trans K).source, (J.trans K).target, hx, Subgroup.coe_mul, mul_smul, ← hv]

end WP.V5.GenuineChildCut.TightReturn
end
