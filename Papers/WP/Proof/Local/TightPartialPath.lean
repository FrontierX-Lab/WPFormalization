import Papers.WP.Proof.Tight.ProtectedCappedClasses

/-! The inverse image of the punctured source in the target plane is path connected. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut.TightFill
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Local.ConformalWitness.CuspDiskFamily
variable (Γ Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

local notation "π₀" => OrbitSurface.projection Γ
local notation "π₁" => OrbitSurface.projection Δ

theorem punctured_connected (T : Set ℍ) (hT : T.Countable) : IsPathConnected Tᶜ := by
  let e : ℍ ≃ₜ ℂ := planeCoordinates.trans Complex.equivRealProdCLM.symm.toHomeomorph
  have h : IsPathConnected (e '' T)ᶜ :=
    (hT.image e).isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have he : e.symm '' (e '' T)ᶜ = Tᶜ := by
    rw [← e.image_compl, image_image]
    simp
  rw [← he]
  exact h.image e.symm.continuous

omit [IsCancelSMul Δ ℍ] in
theorem preimage_connected (B : Set (OrbitSurface Δ)) (hb : Bᶜ.Countable) :
    IsPathConnected (π₁ ⁻¹' B) := by
  have h (o : OrbitSurface Δ) : {z : ℍ | π₁ z = o}.Countable := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Δ o
    apply (countable_range (fun a : Δ => a • z)).mono
    intro w hw
    exact (OrbitSurface.projection_eq_iff Δ z w).mp hw.symm
  have hc : (π₁ ⁻¹' Bᶜ).Countable := by
    apply (hb.biUnion (fun i _ => h i)).mono
    exact fun z hz => mem_iUnion₂.mpr ⟨π₁ z,hz,rfl⟩
  simpa only [preimage_compl, compl_compl] using punctured_connected _ hc

variable (i : C(OrbitSurface Γ, OrbitSurface Δ)) (hi : IsOpenEmbedding i)
  (F : C(ℍ, ℍ)) (e : Γ →* Δ)
variable (hf : ∀ z, OrbitSurface.projection Δ (F z) = i (OrbitSurface.projection Γ z))
  (he : ∀ a z, F (a • z) = e a • F z)

include hi hf in
theorem develop_local : IsLocalHomeomorph F := by
  have h : IsLocalHomeomorph (π₁ ∘ F) := by
    rw [show π₁ ∘ F = i ∘ π₀ from funext hf]
    exact hi.isLocalHomeomorph.comp (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph
  exact h.of_comp (OrbitSurface.projection_isCoveringMap Δ).isLocalHomeomorph F.continuous

include hi hf in
theorem reach (hs : (range i)ᶜ.Countable) (w : ℍ) (hw : π₁ w ∈ range i) :
    ∃ z, F z = w := by
  let z := UpperHalfPlane.I
  have hz : π₁ (F z) ∈ range i := ⟨π₀ z, (hf z).symm⟩
  obtain ⟨p,hp⟩ := (preimage_connected Δ (range i) hs).joinedIn (F z) hz w hw
  let E := hi.isEmbedding.toHomeomorph
  let v : C(unitInterval, OrbitSurface Γ) :=
    ⟨fun t => E.symm ⟨π₁ (p t),hp t⟩,
      E.symm.continuous.comp (((OrbitSurface.continuous_projection Δ).comp
        p.continuous).subtype_mk hp)⟩
  have hv (t) : i (v t) = π₁ (p t) := congrArg Subtype.val (E.apply_symm_apply _)
  have h₀ : v 0 = π₀ z := hi.injective (by rw [hv,p.source,hf])
  let H := OrbitSurface.projection_isCoveringMap Γ
  let q := H.liftPath v z h₀
  have hq (t) : π₀ (q t) = v t := congrFun (H.liftPath_lifts ..) t
  have heq : π₁ ∘ (F ∘ q) = π₁ ∘ p := funext fun t =>
    (hf (q t)).trans ((congrArg i (hq t)).trans (hv t))
  have hq' : q 0 = z := H.liftPath_zero ..
  have heq' := (OrbitSurface.projection_isCoveringMap Δ).eq_of_comp_eq
    (F.continuous.comp q.continuous) p.continuous heq 0
    (show F (q 0) = p 0 by rw [hq',p.source])
  exact ⟨q 1, (congrFun heq' 1).trans p.target⟩

include hi hf he in
theorem onto_of_countable (hs : (range i)ᶜ.Countable) : Function.Surjective e := by
  intro d
  let z := UpperHalfPlane.I
  have hw : π₁ (d • F z) ∈ range i := ⟨π₀ z, by rw [OrbitSurface.projection_smul, hf]⟩
  obtain ⟨w, hw'⟩ := reach Γ Δ i hi F hf hs _ hw
  have hh : π₀ z = π₀ w := hi.injective (by
    rw [← hf, ← hf, hw', OrbitSurface.projection_smul])
  obtain ⟨a, rfl⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp hh
  exact ⟨a, IsCancelSMul.right_cancel _ _ (F z) ((he a z).symm.trans hw')⟩

end WP.V5.GenuineChildCut.TightFill
