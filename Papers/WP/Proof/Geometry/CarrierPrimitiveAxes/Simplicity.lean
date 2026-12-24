import Papers.WP.Proof.Geometry.CarrierPrimitiveAxes.Noncyclic
import Papers.WP.Proof.Geometry.HyperbolicAxisCongruence

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierAxes
open Set WP.External.HyperbolicPacking WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel

/-- A cyclic ACTUAL graph image forces every ORIGINAL carried primitive
axis to be simple. A hypothetical self-crossing supplies another deck mover
in the SAME actual component, hence in the same cyclic subgroup. -/
theorem primitive_simple_of_carrierDeckGroup_isCyclic
    (S : QuotientSurface.{u}) (hc : S.domain = univ) (C : PrimitiveGeometry.{u,v} S)
    (l : SL2Lift (sourceDeck S)) (N : EmbeddedNetwork.{u,0} S.Point)
    [PreconnectedSpace N.support] (z : ℍ) (hz : S.project z ∈ N.support)
    (hcyc : IsCyclic (CarrierMonodromy.carrierDeckGroup S hc l N.support z hz))
    (γ : C.Primitive) (hγ : C.trace γ ⊆ N.support) :
    Set.InjOn (S.project ∘ (C.representative γ).axis) (Ico 0 (C.length γ)) := by
  let : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
  let : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l
  let H := CarrierMonodromy.carrierDeckGroup S hc l N.support z hz
  let : IsCyclic H := hcyc
  let : CommGroup H := IsCyclic.commGroup
  obtain ⟨d, hd, haxis⟩ := exists_based_primitive_axis S hc C l N z hz γ hγ
  let a : ℝ → ℍ := fun t => d • (C.representative γ).axis t
  let g := d * axisElement S C l γ * d⁻¹
  have ha : Isometry a := (isometry_smul ℍ (d : SL(2, ℝ))).comp (C.representative γ).isometry
  have htrans : ∀ t, (g : SL(2, ℝ)) • a t = a (t + C.length γ) := by
    intro t
    change (d * axisElement S C l γ * d⁻¹) • (d • (C.representative γ).axis t) = _
    rw [mul_smul, mul_smul, inv_smul_smul, axisElement_translates]
  have hgHyper : 2 < |Matrix.trace (g : SL(2, ℝ)).val| := by
    change 2 < |Matrix.trace ((d : SL(2, ℝ)) * (axisElement S C l γ : SL(2, ℝ)) * (d : SL(2, ℝ))⁻¹).val|
    rw [Axial.trace_conjugate]
    exact axisElement_hyperbolic S C l γ
  have hgPrim := conjugate_primitive (axisElement S C l γ) d (axisElement_primitive S C l γ)
  apply FreeLoops.injOn_Ico_of_period_congruence _ _ (C.representative γ).period_pos
  intro s t he
  obtain ⟨b, hb⟩ := (CoherentLift.source_lift_projection_eq_iff S hc l
    ((C.representative γ).axis s) ((C.representative γ).axis t)).mp he
  change b • (C.representative γ).axis s = (C.representative γ).axis t at hb
  let B := d * b * d⁻¹
  have hBaxis : B • a s = a t := by
    dsimp only [B, a]
    rw [mul_smul, mul_smul, inv_smul_smul, hb]
  have hBmem : B ∈ H := by
    apply CarrierMonodromy.mem_carrierDeckGroup_of_joinedIn S hc l N.support z hz B
    have hBs := CarrierMonodromy.joinedIn_smul S hc l N.support B (haxis s)
    change JoinedIn (S.project ⁻¹' N.support) (B • z) (B • a s) at hBs
    rw [hBaxis] at hBs
    exact (haxis t).trans hBs.symm
  let gH : H := ⟨g, hd⟩
  let bH : H := ⟨B, hBmem⟩
  have hcomm : Commute B g := congrArg Subtype.val (mul_comm bH gH)
  obtain ⟨m, hm⟩ := (Axial.PrimitiveRoots.commute_iff_zpow_of_primitive_root l.group
    g g hgHyper hgPrim 1 (by norm_num) (by simp) B).mp hcomm
  refine ⟨m, ?_⟩
  have heq : a t = a (s + m * C.length γ) := by
    calc
      a t = B • a s := hBaxis.symm
      _ = g ^ m • a s := by rw [hm]
      _ = _ := Axial.PrimitiveRoots.zpow_smul_axis (g : SL(2, ℝ)) a (C.length γ) htrans m s
  exact ha.injective heq

/-- Nonannularity of a single nonsimple original primitive is now a theorem
about its true actual graph image, rather than a supplied support field. -/
theorem carrierDeckGroup_not_isCyclic_of_nonsimple
    (S : QuotientSurface.{u}) (hc : S.domain = univ) (C : PrimitiveGeometry.{u,v} S)
    (l : SL2Lift (sourceDeck S)) (N : EmbeddedNetwork.{u,0} S.Point)
    [PreconnectedSpace N.support] (z : ℍ) (hz : S.project z ∈ N.support)
    (γ : C.Primitive) (hγ : C.trace γ ⊆ N.support)
    (hns : ¬Set.InjOn (S.project ∘ (C.representative γ).axis) (Ico 0 (C.length γ))) :
    ¬IsCyclic (CarrierMonodromy.carrierDeckGroup S hc l N.support z hz) := by
  intro hcyc
  exact hns (primitive_simple_of_carrierDeckGroup_isCyclic S hc C l N z hz hcyc γ hγ)

end WP.V5.Stage1.CarrierAxes
