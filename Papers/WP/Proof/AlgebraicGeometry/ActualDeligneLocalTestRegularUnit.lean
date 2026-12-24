import Papers.WP.Proof.AlgebraicGeometry.ActualLocalTestRegularFunction

/-! Naturality of a unit over reduced local rings yields one regular unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

theorem regularUnit {R : Type} [CommRing R] [IsDomain R]
    (d : ∀ {C : Type} [CommRing C] [IsReduced C] [IsLocalRing C], (R →+* C) → Cˣ)
    (hd : ∀ {C D : Type} [CommRing C] [IsReduced C] [IsLocalRing C]
      [CommRing D] [IsReduced D] [IsLocalRing D] (f : R →+* C) (u : C →+* D),
      Units.map u.toMonoidHom (d f) = d (u.comp f)) :
    ∃ z : Rˣ, ∀ {C : Type} [CommRing C] [IsReduced C] [IsLocalRing C] (f : R →+* C),
      d f = Units.map f.toMonoidHom z := by
  obtain ⟨x,hx⟩ := actualLocalTestRegularFunction (R := R) (fun f => (d f).val)
    (fun f u => congrArg Units.val (hd f u))
  obtain ⟨y,hy⟩ := actualLocalTestRegularFunction (R := R) (fun f => ((d f)⁻¹).val)
    (fun f u => congrArg Units.val ((map_inv (Units.map u.toMonoidHom) (d f)).trans
      (congrArg Inv.inv (hd f u))))
  have h : x * y = 1 := by
    let f := algebraMap R (FractionRing R)
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_one, ← hx f, ← hy f, ← Units.val_mul, mul_inv_cancel]
    rfl
  refine ⟨⟨x,y,h,(mul_comm _ _).trans h⟩, ?_⟩
  intro C _ _ _ f
  exact Units.ext (hx f)

end WP.AlgebraicGeometry.MarkedCurves.Deligne
