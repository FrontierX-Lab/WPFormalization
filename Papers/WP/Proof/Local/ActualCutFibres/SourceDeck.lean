import Papers.WP.Proof.Local.ActualCutFibres.Holonomy

/-! Pointwise SAME actual deck dictionary from the existing ordinary core
coordinate realization. It asserts no measurable dependence of C(s). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set
namespace WP.V5.ActualCutFibres
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.External.HyperbolicPacking

/-- The SAME actual source PSL subgroup is the conjugate of the represented
holonomy subgroup. This follows from the literal isometry-deck equality and
the already proved injectivity of the actual PSL action. -/
theorem sourceDeck_eq_of_core (S : QuotientSurface.{u}) (Gamma : SurfaceGroup)
    (C : CoreCoordinateRealization S Gamma) :
    sourceDeck S = Gamma.val.group.map (MulAut.conj C.coordinate).toMonoidHom := by
  ext a
  change pslToIsometryHom a ∈ S.Γ ↔
    a ∈ Gamma.val.group.map (MulAut.conj C.coordinate).toMonoidHom
  rw [C.group_eq]
  constructor
  · rintro ⟨b,hb,he⟩
    have hba : b=a := pslToIsometryHom_injective he
    exact hba ▸ hb
  · intro ha
    exact ⟨a,ha,rfl⟩

end WP.V5.ActualCutFibres
