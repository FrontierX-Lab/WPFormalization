import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.OrbitMonodromy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CyclicFaces
open Set _root_.Topology WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Any two lift components over the SAME path-connected actual region
are related by ONE original deck element, produced by a genuine path lift. -/
theorem subregion_components_deck_transporter
    (U : Set (OrbitSurface Γ)) [PathConnectedSpace U]
    (x y : ℍ) (hx : OrbitSurface.projection Γ x ∈ U) (hy : OrbitSurface.projection Γ y ∈ U) :
    ∃ g : Γ, g • connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x =
      connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) y := by
  let p := PathConnectedSpace.somePath (⟨OrbitSurface.projection Γ x,hx⟩ : U)
    ⟨OrbitSurface.projection Γ y,hy⟩
  let f : C(unitInterval,OrbitSurface Γ) :=
    (⟨Subtype.val,continuous_subtype_val⟩ : C(U,OrbitSurface Γ)).comp p.toContinuousMap
  let cov := (Loops.projection_isQuotientCoveringMap Γ).isCoveringMap
  obtain ⟨F,hF,hF0⟩ := cov.exists_path_lifts f x (congrArg Subtype.val p.source)
  have hF1 : OrbitSurface.projection Γ (F 1) = OrbitSurface.projection Γ y :=
    (congrFun hF 1).trans (congrArg Subtype.val p.target)
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ (F 1) y).mp hF1
  let P : Path x (F 1) := {toFun := F,continuous_toFun := F.continuous,source' := hF0,target' := rfl}
  have hpU (t : unitInterval) : P t ∈ OrbitSurface.projection Γ ⁻¹' U := by
    change OrbitSurface.projection Γ (F t) ∈ U
    have ht : OrbitSurface.projection Γ (F t) = (p t).val := congrFun hF t
    exact ht.symm ▸ (p t).property
  have hmem : F 1 ∈ connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x := by
    exact ((isConnected_range P.continuous).isPreconnected.subset_connectedComponentIn
      (show x ∈ Set.range P from ⟨0,P.source⟩) (Set.range_subset_iff.mpr hpU)) ⟨1,P.target⟩
  have he := connectedComponentIn_eq hmem
  have hInv : (fun w : ℍ => g • w) '' (OrbitSurface.projection Γ ⁻¹' U) =
      OrbitSurface.projection Γ ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      change OrbitSurface.projection Γ (g • v) ∈ U
      rwa [OrbitSurface.projection_smul]
    · intro hw
      refine ⟨g⁻¹ • w,?_,smul_inv_smul g w⟩
      change OrbitSurface.projection Γ (g⁻¹ • w) ∈ U
      rwa [OrbitSurface.projection_smul]
  refine ⟨g,?_⟩
  change (fun w : ℍ => g • w) '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x = _
  rw [he]
  have ht := (Homeomorph.smul (g : SL(2,ℝ))).image_connectedComponentIn (hpU 1)
  change (fun w : ℍ => g • w) '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) (F 1) =
    connectedComponentIn ((fun w : ℍ => g • w) '' (OrbitSurface.projection Γ ⁻¹' U)) (g • F 1) at ht
  rw [hInv,hg] at ht
  exact ht

/-- The SAME deck transporter simultaneously gives the real stabilizer
conjugacy; neither an independent conjugator nor a period is selected. -/
theorem subregion_stabilizer_deck_conjugacy
    (U : Set (OrbitSurface Γ)) [PathConnectedSpace U]
    (x y : ℍ) (hx : OrbitSurface.projection Γ x ∈ U) (hy : OrbitSurface.projection Γ y ∈ U) :
    ∃ g : Γ,
      g • connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x =
        connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) y ∧
      MulAction.stabilizer Γ (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) y) =
        (MulAction.stabilizer Γ (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x)).map
          (MulAut.conj g).toMonoidHom := by
  obtain ⟨g,hg⟩ := subregion_components_deck_transporter Γ U x y hx hy
  exact ⟨g,hg,by rw [←hg,MulAction.stabilizer_smul_eq_stabilizer_map_conj]⟩

end WP.V5.Stage1.CyclicFaces
