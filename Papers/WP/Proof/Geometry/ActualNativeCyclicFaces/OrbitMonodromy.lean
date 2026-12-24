import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.CylinderPI1
import Papers.WP.Proof.Geometry.CarrierMonodromy.Components
import Papers.WP.Proof.Topology.LocalHomeomorphLocalPathConnected

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CyclicFaces
open Set _root_.Topology
open WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Literal based image of the actual subregion inclusion into the complete
orbit quotient. The complete cover is not assumed to have finite area. -/
def subregionMonodromy (U : Set (OrbitSurface Γ)) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∈ U) :
    FundamentalGroup U ⟨OrbitSurface.projection Γ z,hz⟩ →* Γᵐᵒᵖ :=
  (Loops.fundamentalGroupEquiv Γ z).toMonoidHom.comp
    (FundamentalGroup.mapOfEq ⟨Subtype.val,continuous_subtype_val⟩ rfl)

/-- A computed ordinary subgroup, with no geometric property asserted. -/
def subregionDeckGroup (U : Set (OrbitSurface Γ)) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∈ U) : Subgroup Γ :=
  (subregionMonodromy Γ U z hz).range.unop

/-- The actual inclusion monodromy is calculated from a true same-cover
path lift, with the opposite-loop convention preserved. -/
theorem subregionMonodromy_of_lift (U : Set (OrbitSurface Γ)) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∈ U) (g : Γ)
    (q : Path (⟨OrbitSurface.projection Γ z,hz⟩ : U) ⟨OrbitSurface.projection Γ z,hz⟩)
    (F : Path z (g • z)) (hF : ∀t, OrbitSurface.projection Γ (F t) = (q t).val) :
    subregionMonodromy Γ U z hz (FundamentalGroup.fromPath ⟦q⟧) = MulOpposite.op g := by
  have hp : q.map continuous_subtype_val = Loops.projectedLoop Γ g F := by
    ext t
    exact (hF t).symm
  have hm : FundamentalGroup.mapOfEq (⟨Subtype.val,continuous_subtype_val⟩ : C(U,OrbitSurface Γ)) rfl
      (FundamentalGroup.fromPath ⟦q⟧) = Loops.projectedLoopClass Γ g F := by
    rw [FundamentalGroup.mapOfEq_apply]
    change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q)
      (⟨Subtype.val,continuous_subtype_val⟩ : C(U,OrbitSurface Γ))).cast rfl rfl = _
    rw [←Path.Homotopic.Quotient.mk_map,←Path.Homotopic.Quotient.mk_cast]
    exact congrArg (fun p => Path.Homotopic.Quotient.mk p) hp
  change Loops.fundamentalGroupEquiv Γ z
    (FundamentalGroup.mapOfEq (⟨Subtype.val,continuous_subtype_val⟩ : C(U,OrbitSurface Γ)) rfl
      (FundamentalGroup.fromPath ⟦q⟧)) = _
  rw [hm]
  exact Loops.fundamentalGroupEquiv_projectedLoop Γ g F

/-- The computed based image is exactly the real upstairs path-component
criterion, before imposing any simple-connectivity or cyclic marking. -/
theorem mem_subregionDeckGroup_iff_joinedIn (U : Set (OrbitSurface Γ)) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∈ U) (g : Γ) :
    g ∈ subregionDeckGroup Γ U z hz ↔ JoinedIn (OrbitSurface.projection Γ ⁻¹' U) z (g • z) := by
  constructor
  · rintro ⟨c,hcg⟩
    induction c using Quotient.ind with
    | _ q =>
      let f : C(unitInterval,OrbitSurface Γ) :=
        (⟨Subtype.val,continuous_subtype_val⟩ : C(U,OrbitSurface Γ)).comp q.toContinuousMap
      have hf0 : f 0 = OrbitSurface.projection Γ z := congrArg Subtype.val q.source
      let cov := (Loops.projection_isQuotientCoveringMap Γ).isCoveringMap
      obtain ⟨F,hF,hF0⟩ := cov.exists_path_lifts f z hf0
      have hF1 : OrbitSurface.projection Γ (F 1) = OrbitSurface.projection Γ z :=
        (congrFun hF 1).trans (congrArg Subtype.val q.target)
      obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff Γ z (F 1)).mp hF1.symm
      let P : Path z (b • z) := {
        toFun := F
        continuous_toFun := F.continuous
        source' := hF0
        target' := hb.symm }
      have hP : ∀t, OrbitSurface.projection Γ (P t) = (q t).val := fun t => congrFun hF t
      have hcb := subregionMonodromy_of_lift Γ U z hz b q P hP
      have hbg : b = g := MulOpposite.op_injective (hcb.symm.trans hcg)
      subst b
      refine ⟨P,fun t => ?_⟩
      change OrbitSurface.projection Γ (P t) ∈ U
      rw [hP t]
      exact (q t).property
  · intro h
    let F := h.somePath
    have hend : OrbitSurface.projection Γ (g • z) = OrbitSurface.projection Γ z :=
      OrbitSurface.projection_smul Γ g z
    let q : Path (⟨OrbitSurface.projection Γ z,hz⟩ : U) ⟨OrbitSurface.projection Γ z,hz⟩ := {
      toFun := fun t => ⟨OrbitSurface.projection Γ (F t),h.somePath_mem t⟩
      continuous_toFun := ((OrbitSurface.continuous_projection Γ).comp F.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (OrbitSurface.projection Γ) F.source)
      target' := Subtype.ext ((congrArg (OrbitSurface.projection Γ) F.target).trans hend) }
    exact ⟨FundamentalGroup.fromPath ⟦q⟧,subregionMonodromy_of_lift Γ U z hz g q F (fun _ => rfl)⟩

/-- Whole real path-component stabilizer, not an arbitrary selected group. -/
theorem subregionDeckGroup_eq_path_stabilizer (U : Set (OrbitSurface Γ)) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∈ U) :
    subregionDeckGroup Γ U z hz = MulAction.stabilizer Γ
      (pathComponentIn (OrbitSurface.projection Γ ⁻¹' U) z) := by
  have mapPath (g : Γ) {x y : ℍ}
      (h : JoinedIn (OrbitSurface.projection Γ ⁻¹' U) x y) :
      JoinedIn (OrbitSurface.projection Γ ⁻¹' U) (g • x) (g • y) := by
    apply (h.map ((isometry_smul ℍ (g : SL(2,ℝ))).continuous.continuousOn)).mono
    rintro v ⟨w,hw,rfl⟩
    change OrbitSurface.projection Γ (g • w) ∈ U
    rwa [OrbitSurface.projection_smul]
  ext g
  rw [mem_subregionDeckGroup_iff_joinedIn]
  constructor
  · intro hg
    change g • pathComponentIn (OrbitSurface.projection Γ ⁻¹' U) z = _
    apply Subset.antisymm
    · rintro x ⟨y,hy,rfl⟩
      exact hg.trans (mapPath g hy)
    · intro x hx
      refine ⟨g⁻¹ • x,?_,smul_inv_smul g x⟩
      have hback : JoinedIn (OrbitSurface.projection Γ ⁻¹' U) z (g⁻¹ • z) := by
        simpa only [inv_smul_smul] using mapPath g⁻¹ hg.symm
      exact hback.trans (mapPath g⁻¹ hx)
  · intro hg
    have hz' : z ∈ pathComponentIn (OrbitSurface.projection Γ ⁻¹' U) z := JoinedIn.refl hz
    have hmem : g • z ∈ g • pathComponentIn (OrbitSurface.projection Γ ⁻¹' U) z := ⟨z,hz',rfl⟩
    change g • pathComponentIn (OrbitSurface.projection Γ ⁻¹' U) z = _ at hg
    rwa [hg] at hmem

/-- Local path connectivity is derived for the real restricted covering;
no finite area of the full quotient is required. -/
theorem subregionDeckGroup_eq_connected_stabilizer
    (U : Set (OrbitSurface Γ)) [LocallyPathConnectedSpace U]
    (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ U) :
    subregionDeckGroup Γ U z hz = MulAction.stabilizer Γ
      (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) z) := by
  let : LocallyPathConnectedSpace (OrbitSurface.projection Γ ⁻¹' U) :=
    CarrierComponents.locallyPathConnected_of_localHomeomorph
      (((Loops.projection_isQuotientCoveringMap Γ).isCoveringMap.restrictPreimage U).isLocalHomeomorph)
  rw [subregionDeckGroup_eq_path_stabilizer,
    CarrierComponents.pathComponentIn_eq_connectedComponentIn_of_locallyPathConnected _ z hz]

end WP.V5.Stage1.CyclicFaces
