import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedDownstairsChambers

/-! The oriented marking on a fixed original chamber reads a relative
deck automorphism. Changing the chamber transport changes only its
inner representative. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN

variable (Γ : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Γ)
variable (f : MulAut (Deck Γ)) (E : Vertex Γ cut ≃ Vertex Γ cut)
  (hE : ∀ (g : Deck Γ) (v : Vertex Γ cut), E (g • v) = f g • E v)
  (v : Vertex Γ cut) (d : Deck Γ) (hd : E v = d • v)

local notation "H" => componentStabilizer Γ cut v

/-- The literal restriction of the original marking returns to the
chosen chamber by the indicated actual deck translate. -/
def originalRelativeChamberMarking : MulAut H where
  toFun g := ⟨d⁻¹ * f g.val * d, by
    have hg : f g.val • E v = E v :=
      (hE g.val v).symm.trans (congrArg E ((mem_componentStabilizer_iff Γ cut v g.val).mp g.property))
    apply (mem_componentStabilizer_iff Γ cut v _).mpr
    change (d⁻¹ * f g.val * d) • v = v
    rw [mul_smul,mul_smul,← hd,hg,hd,inv_smul_smul]⟩
  invFun g := ⟨f.symm (d*g.val*d⁻¹), by
    have hg : g.val • v = v := (mem_componentStabilizer_iff Γ cut v g.val).mp g.property
    apply (mem_componentStabilizer_iff Γ cut v _).mpr
    apply E.injective
    change E (f.symm (d*g.val*d⁻¹) • v) = E v
    rw [hE,f.apply_symm_apply,hd,mul_smul,inv_smul_smul,mul_smul,hg]⟩
  left_inv g := by
    apply Subtype.ext
    change f.symm (d*(d⁻¹*f g.val*d)*d⁻¹) = _
    rw [show d*(d⁻¹*f g.val*d)*d⁻¹ = f g.val by group,f.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    change d⁻¹*f (f.symm (d*g.val*d⁻¹))*d = _
    rw [f.apply_symm_apply]
    group
  map_mul' g h := by
    apply Subtype.ext
    change d⁻¹*f (g.val*h.val)*d = (d⁻¹*f g.val*d)*(d⁻¹*f h.val*d)
    rw [map_mul]
    group

/-- The original relative marking is independent of the chosen
based chamber transport in the actual outer group. -/
theorem originalRelativeChamberMarking_change_transport
    (e : Deck Γ) (he : E v = e • v) :
    ∃ a : H, ∀ g : H,
      originalRelativeChamberMarking Γ cut f E hE v e he g =
        a * originalRelativeChamberMarking Γ cut f E hE v d hd g * a⁻¹ := by
  let a : H := ⟨e⁻¹*d,by
    apply (mem_componentStabilizer_iff Γ cut v _).mpr
    change (e⁻¹*d) • v = v
    rw [mul_smul,← hd,he,inv_smul_smul]⟩
  refine ⟨a,fun g => Subtype.ext ?_⟩
  change e⁻¹*f g.val*e = (e⁻¹*d)*(d⁻¹*f g.val*d)*(e⁻¹*d)⁻¹
  group

/-- On the original marked holonomies, restriction and inverse
precomposition agree up to one global conjugation on that chamber. -/
theorem originalRelativeChamberMarking_inverse_holonomy
    {R : CofiniteSurfaceGroup} (hΓ : R.val = Γ) (ρ : Representation R)
    (g : H) :
    let e : Deck Γ ≃* Deck R.val := MulEquiv.subgroupCongr (congrArg Deck hΓ.symm)
    let a := ρ.hom (e (f.symm d))
    ρ.hom (e (f.symm g.val)) =
      a⁻¹ * ρ.hom (e (((originalRelativeChamberMarking Γ cut f E hE v d hd).symm g).val)) * a := by
  intro e a
  change ρ.hom (e (f.symm g.val)) = a⁻¹ * ρ.hom (e (f.symm (d*g.val*d⁻¹))) * a
  dsimp only [a]
  simp only [map_mul,map_inv]
  group

/-- An ambient peripheral relabelling with the same original half-side
induces a conjugacy inside the genuine chamber deck subgroup. -/
theorem originalRelativeChamberMarking_peripheral_in_chamber
    (p : H) (a : Deck Γ) (hWord : f p.val = a*p.val*a⁻¹) (ha : E v = a • v) :
    ∃ c : H, originalRelativeChamberMarking Γ cut f E hE v d hd p = c*p*c⁻¹ := by
  let c : H := ⟨d⁻¹*a,by
    apply (mem_componentStabilizer_iff Γ cut v _).mpr
    change (d⁻¹*a) • v = v
    rw [mul_smul,← ha,hd,inv_smul_smul]⟩
  refine ⟨c,Subtype.ext ?_⟩
  change d⁻¹*f p.val*d = (d⁻¹*a)*p.val*(d⁻¹*a)⁻¹
  rw [hWord]
  group

/-- For an actual labelled cusp, its unique incident chamber forces
ambient preservation of the positive peripheral to be internal. -/
theorem originalRelativeChamberMarking_cusp_in_chamber
    (hS : IsSimpleCut Γ cut) (p : H) (hP : IsParabolicPSL (p.val : PSL2))
    (a : Deck Γ) (hWord : f p.val = a*p.val*a⁻¹) :
    ∃ c : H, originalRelativeChamberMarking Γ cut f E hE v d hd p = c*p*c⁻¹ := by
  have hv : p.val • v = v := (mem_componentStabilizer_iff Γ cut v p.val).mp p.property
  have hf : f p.val • E v = E v := (hE p.val v).symm.trans (congrArg E hv)
  have hMove : p.val*a⁻¹ = a⁻¹*f p.val := by rw [hWord]; group
  have hFix : p.val • (a⁻¹ • E v) = a⁻¹ • E v := by
    rw [← mul_smul,hMove,mul_smul,hf]
  obtain ⟨u,_,hUniq⟩ := parabolic_fixes_unique_native_component Γ cut hS p.val hP
  have he := (hUniq (a⁻¹ • E v) hFix).trans (hUniq v hv).symm
  apply originalRelativeChamberMarking_peripheral_in_chamber Γ cut f E hE v d hd p a hWord
  exact (smul_inv_smul a (E v)).symm.trans (congrArg (a • ·) he)

end WP.V5.Local.CutTree
