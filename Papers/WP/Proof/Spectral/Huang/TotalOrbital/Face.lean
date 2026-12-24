import Papers.WP.Proof.Spectral.Huang.UnmarkedOrbital.Source

/-! The original cusp-first zero face, with literal physical slot values.
No representation is chosen and no Borel statement is assumed. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set
namespace WP.V5.TotalOrbital
open WP.External WP.V5.Spectral WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.FN WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

lemma face_slot_positive {a k:ℕ}
    (L:LengthFace (a+k) {i|i.val<a}) (i:Fin k) :
    0<L.val (Fin.natAdd a i) := by
  apply (L.property (Fin.natAdd a i)).2
  change ¬a+i.val<a
  omega

lemma face_vector {a k:ℕ} (L:LengthFace (a+k) {i|i.val<a}) :
    L.val=carrierBoundaryLengths a (fun i=>L.val (Fin.natAdd a i)) := by
  funext j
  refine Fin.addCases (fun i=>?_) (fun i=>?_) j
  · have hz:L.val (Fin.castAdd k i)=0:=(L.property _).1 (by exact i.isLt)
    simpa only [carrierBoundaryLengths,Fin.append_left] using hz
  · simp only [carrierBoundaryLengths,Fin.append_right]

/-- The SAME actual homomorphism at its equivalent literal cusp-first vector.
There is no arbitrary group decoder, new marking, or selected representative. -/
def cuspFirstRepresentation {R:CofiniteSurfaceGroup} {a k:ℕ}
    {P:PeripheralSystem R.val (a+k)}
    (t:TotalRepresentation P {i|i.val<a}) :
    BorderedWP.MarkedRepresentation P
      (carrierBoundaryLengths a (fun i=>t.val.1.val (Fin.natAdd a i))) :=
  ⟨t.val.2,by rw [←face_vector t.val.1];exact t.property⟩

/-- Ordinary re-marking changes the actual image group by conjugacy. -/
lemma remarking_range {R:CofiniteSurfaceGroup} (rho tau:Representation R)
    (alpha:MulAut (Deck R.val)) (C:PSL2)
    (h:∀b,tau.hom b=C⁻¹*rho.hom (alpha b)*C) :
    rho.hom.range.map (MulAut.conj C⁻¹).toMonoidHom=tau.hom.range := by
  ext z
  constructor
  · intro hz
    obtain ⟨d,hd,rfl⟩:=Subgroup.mem_map.mp hz
    obtain ⟨b,rfl⟩:=hd
    refine ⟨alpha.symm b,?_⟩
    change tau.hom (alpha.symm b)=C⁻¹*rho.hom b*(C⁻¹)⁻¹
    simpa only [alpha.apply_symm_apply,inv_inv] using h (alpha.symm b)
  · rintro ⟨b,rfl⟩
    apply Subgroup.mem_map.mpr
    refine ⟨rho.hom (alpha b),⟨alpha b,rfl⟩,?_⟩
    simpa only [MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_coe,MulAut.conj_apply,inv_inv] using (h b).symm

end WP.V5.TotalOrbital
