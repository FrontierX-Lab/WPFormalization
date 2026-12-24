import Papers.WP.Proof.Spectral.Classical.ActualPantsFundamentalGeneration
import Papers.WP.Proof.Spectral.Funnel.MarkedTopology.ThreeEndedReference
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeQuotientMonodromy

/-! Lift the two actual reference meridians using their van Kampen characterization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Spectral.Classical WP.V5.Spectral.MarkedTopologyProof
open WP.V5.Stage1.CorePI1 WP.V5.Stage1.CoherentLift

local notation "q" => QuotientGroup.mk' (Subgroup.center SL(2,ℝ))

/-- Exact covering monodromy based at the lift of the shared meridian basepoint. -/
def referenceMeridianDeckEquiv (Γ : SurfaceGroup) (z : ℍ)
    (e : OrbitSurface Γ ≃ₜ PantsInterior) (hz : e (projection Γ z) = pantsInteriorBasepoint) :
    FundamentalGroup PantsInterior pantsInteriorBasepoint ≃* Deck Γ := by
  letI : DiscreteTopology (Deck Γ) := Γ.property.1
  let h := nativeSurface_fundamentalGroup (Deck Γ) Γ.property.2 z
  let f := MulEquiv.ofBijective
    (FundamentalGroup.map (⟨e,e.continuous⟩ : C(OrbitSurface Γ,PantsInterior)) (projection Γ z))
    (pi1_map_homeomorph_bijective e (projection Γ z))
  rw [← hz]
  exact f.symm.trans h

private theorem generated_meridians_transport {G : Type*} [Group G]
    (e : FundamentalGroup PantsInterior pantsInteriorBasepoint ≃* G) :
    Subgroup.closure {e pantsInteriorLeftMeridian,e pantsInteriorRightMeridian} = ⊤ := by
  have hMap := congrArg (fun S : Subgroup (FundamentalGroup PantsInterior pantsInteriorBasepoint) =>
    S.map e.toMonoidHom) pantsInterior_meridians_generate
  rw [MonoidHom.map_closure,Subgroup.map_top,e.toMonoidHom.range_eq_top.mpr e.surjective] at hMap
  simpa only [Set.image_insert_eq,Set.image_singleton,MulEquiv.coe_toMonoidHom] using hMap

/-- The free reference meridians supply an exact coherent SL lift on the original deck. -/
def coherentLift_from_meridians (Γ : SurfaceGroup)
    (e : FundamentalGroup PantsInterior pantsInteriorBasepoint ≃* Deck Γ) : SL2Lift (Deck Γ) := by
  let A := (QuotientGroup.mk_surjective (e pantsInteriorLeftMeridian : PSL2)).choose
  have hA : q A = (e pantsInteriorLeftMeridian : PSL2) := (QuotientGroup.mk_surjective _).choose_spec
  let B := (QuotientGroup.mk_surjective (e pantsInteriorRightMeridian : PSL2)).choose
  have hB : q B = (e pantsInteriorRightMeridian : PSL2) := (QuotientGroup.mk_surjective _).choose_spec
  let f := (exists_pantsInterior_hom_on_meridians A B).choose
  have hf := (exists_pantsInterior_hom_on_meridians A B).choose_spec
  have hfA : f pantsInteriorLeftMeridian = A := hf.1
  have hfB : f pantsInteriorRightMeridian = B := hf.2
  let σ := f.comp e.symm.toMonoidHom
  have hEq : (q).comp σ = (Deck Γ).subtype := by
    let S : Set (Deck Γ) := {e pantsInteriorLeftMeridian,e pantsInteriorRightMeridian}
    apply MonoidHom.eq_of_eqOn_dense (generated_meridians_transport e)
    rintro x (rfl | rfl)
    · change q (f (e.symm (e pantsInteriorLeftMeridian))) = _
      rw [MulEquiv.symm_apply_apply,hfA]
      exact hA
    · change q (f (e.symm (e pantsInteriorRightMeridian))) = _
      rw [MulEquiv.symm_apply_apply,hfB]
      exact hB
  have hProj (b : Deck Γ) : q (σ b) = (b : PSL2) :=
    DFunLike.congr_fun hEq b
  have hi : Injective σ := by
    intro a b he
    exact Subtype.ext ((hProj a).symm.trans ((congrArg q he).trans (hProj b)))
  let E := MonoidHom.ofInjective hi
  refine ⟨σ.range,E.symm,?_⟩
  intro a
  have he := hProj (E.symm a)
  rwa [MonoidHom.apply_ofInjective_symm] at he

theorem reference_meridians_generate_noncommute {Γ : SurfaceGroup}
    (e : FundamentalGroup PantsInterior pantsInteriorBasepoint ≃* Deck Γ) :
    Subgroup.closure {e pantsInteriorLeftMeridian,e pantsInteriorRightMeridian} = ⊤ ∧
      ¬Commute (e pantsInteriorLeftMeridian) (e pantsInteriorRightMeridian) := by
  refine ⟨generated_meridians_transport e,fun h => pantsInterior_meridians_noncommute ?_⟩
  have he := h.map e.symm.toMonoidHom
  simpa only [MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] using he

#print axioms referenceMeridianDeckEquiv
#print axioms coherentLift_from_meridians
#print axioms reference_meridians_generate_noncommute

end WP.V5.Local.BorderedWP.TraceCoordinates
