import Papers.WP.Proof.Geometry.ActualCuspSeedFrontier
import Papers.WP.Proof.Geometry.ActualConjugateFiniteType
import Papers.WP.Proof.Geometry.ActualConjugatedSimpleCuff

/-! The literal first-contact seed in a normalized cusp frame gives an
original simple cuff with the same physical bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open CompleteFiniteType PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicCollar WP.V5.Local.Statements

/-- An actual finite-area surface of positive pants rank with an original
cusp has an actual bounded simple starting cuff. -/
theorem exists_actual_cusped_simple_pants_seed
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (c : ParabolicCuspClass Γ)
    (hRank : 0 < pantsDimension (completeBorderedGeometry Γ hf).genus
      (completeBorderedGeometry Γ hf).cusps) :
    ∃ d : Classes.Primitive Γ, Classes.length Γ d ≤ 2 * ((OrbitSurface.area Γ univ).toReal + 1) ∧
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ d).axis)
        (Ico 0 (Classes.length Γ d)) := by
  obtain ⟨p,P,_,hP⟩ := exists_unit_cusp_class_frame Γ c
  let H := conjugatedGroup Γ P
  let : DiscreteTopology H := conjugatedGroup_discrete Γ P
  let : IsCancelSMul H ℍ := conjugatedGroup_free Γ P
  have hArea : OrbitSurface.area H univ = OrbitSurface.area Γ univ :=
    conjugate_orbit_total_area Γ P
  let hF : OrbitSurface.area H univ ≠ ⊤ := hArea ▸ hf
  let C := completeBorderedGeometry H hF
  obtain ⟨hGenus,hCusp⟩ := conjugate_complete_finite_type Γ P hf hF
  have hRank' : 0 < pantsDimension C.genus C.cusps := by
    rw [← hGenus,← hCusp]
    exact hRank
  obtain ⟨d,hd,hs⟩ := exists_actual_unit_cusp_simple_pants_seed H hF (toFrameEquiv Γ P p.val)
    (framed_primitive_parabolic Γ P p.val p.property) hP hRank'
  obtain ⟨b,hb,hs'⟩ := exists_original_simple_cuff_of_framed_simple_cuff Γ P d hs
  change Classes.length H d ≤ 2 * ((OrbitSurface.area H univ).toReal + 1) at hd
  rw [hArea] at hd
  exact ⟨b,hb.trans_le hd,hs'⟩

end WP.Geometry.HyperbolicModel.FiniteCut
