import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameSideArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SeparationBorel

/-! Separation of the original physical waist is preserved by the one
actual frame change, with the same two complementary regions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.TupleIntegral WP.V5.Local.WordGraphBorel WP.V5.Stage1
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.RootedGeodesics

/-- Separation of the whole original geodesic is equivalent on the
sampled source surface and in the actually read rooted frame. -/
theorem waistSeparates_from_frame_iff (Γ : SurfaceGroup) (g a b : PSL2) (x : ℍ)
    (l : SL2Lift (Deck Γ)) (lFrame : SL2Lift (Deck (reframedSurface Γ g)))
    (hAxis : axisSet b = (fun z : ℍ => g • z) '' axisSet a)
    (hp : a ∈ (reframedSurface Γ g).val.group ∧ IsAxial a ∧
      x ∉ translatedAxis (reframedSurface Γ g) a)
    (hq : b ∈ Γ.val.group ∧ IsAxial b ∧ g • x ∉ translatedAxis Γ b) :
    waistSeparates ⟨((Γ,b),g • x),hq⟩ ↔
      waistSeparates ⟨((reframedSurface Γ g,a),x),hp⟩ := by
  rw [waistSeparates_iff_actual_other_component _ l,
    waistSeparates_iff_actual_other_component _ lFrame]
  let := nativeMetric Γ
  let Δ := reframedSurface Γ g
  let := nativeMetric Δ
  let T := projection Δ '' axisSet a
  let S := projection Γ '' axisSet b
  let e := (nativeReframe Γ g).symm.toHomeomorph
  have he (z : ℍ) : e (projection Δ z) = projection Γ (g • z) :=
    nativeReframe_symm_projection Γ g z
  have hS : e '' T = S := by
    dsimp only [T,S]
    rw [image_image, hAxis, image_image]
    congr 1
    exact funext he
  have hOpen : e '' waistOpenSide Δ a x = waistOpenSide Γ b (g • x) :=
    actual_waist_open_side_image_from_frame Γ g a b hAxis x
  have hOff (v : OrbitSurface Δ) : e v ∉ S ↔ v ∉ T := by
    rw [← hS, e.injective.mem_set_image]
  have hMap (v : OrbitSurface Δ) (hv : v ∉ T) :
      e '' connectedComponentIn Tᶜ v = connectedComponentIn Sᶜ (e v) := by
    rw [e.image_connectedComponentIn (show v ∈ Tᶜ from hv),e.image_compl,hS]
  change (∃ v ∉ S, waistOpenSide Γ b (g • x) ≠ connectedComponentIn Sᶜ v) ↔
    ∃ v ∉ T, waistOpenSide Δ a x ≠ connectedComponentIn Tᶜ v
  constructor
  · rintro ⟨w,hw,hne⟩
    obtain ⟨v,rfl⟩ := e.surjective w
    have hv := (hOff v).mp hw
    refine ⟨v,hv,fun h => hne ?_⟩
    rw [← hOpen, ← hMap v hv, h]
  · rintro ⟨v,hv,hne⟩
    refine ⟨e v,(hOff v).mpr hv,fun h => hne (e.injective.image_injective ?_)⟩
    exact hOpen.trans (h.trans (hMap v hv).symm)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
