import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameCoefficients

/-! The literal scheme restriction and the module sheaf on the small open
site give the same comparison of actual unit sheaves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {U V : X.Opens}
private abbrev unitOver (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)
private abbrev schemeUnit (U : X.Opens) := SheafOfModules.unit U.toScheme.ringCatSheaf

/-- The actual coefficient detects the isomorphism of unit sheaves over
the original open, because it detects every local component. -/
theorem actualOpenUnitIsoCoefficient_injective :
    Function.Injective (actualOpenUnitIsoCoefficient (X := X) (U := U)) := by
  intro e f he
  apply Iso.ext
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  let h : W.unop.left ≤ U := leOfHom W.unop.hom
  have he' : actualOpenUnitMapCoefficient e.hom = actualOpenUnitMapCoefficient f.hom :=
    congrArg (fun a : Γ(X, U)ˣ => a.val) he
  exact (actualOpenUnitMap_value e.hom h r).trans
    ((congrArg (fun a : Γ(X, U) =>
      (show Γ(X, W.unop.left) from r) * X.presheaf.map (homOfLE h).op a) he').trans
      (actualOpenUnitMap_value f.hom h r).symm)

/-- Actual unit automorphisms commute, with composition read in the
original commutative ring of sections. -/
theorem actualOpenUnitIso_comm (e f : unitOver U ≅ unitOver U) : e ≪≫ f = f ≪≫ e := by
  apply actualOpenUnitIsoCoefficient_injective
  rw [actualOpenUnitIsoCoefficient_comp, actualOpenUnitIsoCoefficient_comp, mul_comm]

private abbrev eqv (U : X.Opens) := (Scheme.Modules.overEquiv U).functor

private def toSchemeUnit (U : X.Opens) : (eqv U).obj (unitOver U) ≅ schemeUnit U :=
  (Scheme.Modules.overFunctorEquiv U).app (SheafOfModules.unit X.ringCatSheaf) ≪≫
    Scheme.Modules.restrictUnitIso U.ι

private theorem schemeUnit_over_mapIso (e : schemeUnit U ≅ schemeUnit U) :
    (eqv U).mapIso (actualSchemeUnitIso_over e) =
      toSchemeUnit U ≪≫ e ≪≫ (toSchemeUnit U).symm := by
  ext1
  simp [actualSchemeUnitIso_over, toSchemeUnit]

/-- Actual scheme unit automorphisms commute as well, through the
same original unit module. -/
theorem actualSchemeUnitIso_comm (e f : schemeUnit U ≅ schemeUnit U) : e ≪≫ f = f ≪≫ e := by
  have hComm := actualOpenUnitIso_comm (actualSchemeUnitIso_over e) (actualSchemeUnitIso_over f)
  have h := congrArg (eqv U).mapIso hComm
  simp only [Functor.mapIso_trans, schemeUnit_over_mapIso] at h
  have h' := congrArg (fun a => (toSchemeUnit U).symm ≪≫ a ≪≫ toSchemeUnit U) h
  apply Iso.ext
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using congrArg Iso.hom h'

/-- The comparison restricted along the actual inclusion of open schemes. -/
def actualSchemeUnitIso_restrict (h : V ≤ U) (e : schemeUnit U ≅ schemeUnit U) :
    schemeUnit V ≅ schemeUnit V :=
  let η := Scheme.Modules.restrictUnitIso (X.homOfLE h)
  η.symm ≪≫ (Scheme.Modules.restrictFunctor (X.homOfLE h)).mapIso e ≪≫ η

/-- The same actual comparison is obtained by restricting before or after
passing between the scheme and the original open site. -/
theorem actualSchemeUnitIso_over_restrict (h : V ≤ U) (e : schemeUnit U ≅ schemeUnit U) :
    actualSchemeUnitIso_over (actualSchemeUnitIso_restrict h e) =
      actualOpenUnitIso_restrict h (actualSchemeUnitIso_over e) := by
  let G := SheafOfModules.overMap X.ringCatSheaf (homOfLE h)
  let H := Scheme.Modules.restrictFunctor (X.homOfLE h)
  let q := actualSchemeUnitIso_over e
  let a := toSchemeUnit U
  let b := toSchemeUnit V
  let d := SheafOfModules.overMapUnitIso (R := X.ringCatSheaf) (homOfLE h)
  let s := Scheme.Modules.restrictUnitIso (X.homOfLE h)
  let n := (Scheme.Modules.overMapCompOverEquiv (homOfLE h)).app (unitOver U)
  let A := (eqv V).mapIso d ≪≫ b
  let B := n ≪≫ H.mapIso a ≪≫ s
  let Q := (eqv V).mapIso (G.mapIso q)
  have hNaturality : Q ≪≫ n = n ≪≫ H.mapIso ((eqv U).mapIso q) := by
    apply Iso.ext
    exact (Scheme.Modules.overMapCompOverEquiv (homOfLE h)).hom.naturality q.hom
  have hN : n.symm ≪≫ Q ≪≫ n = H.mapIso ((eqv U).mapIso q) := by
    apply Iso.ext
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg (fun i => n.inv ≫ i.hom) hNaturality
  have hB : B.symm ≪≫ Q ≪≫ B = actualSchemeUnitIso_restrict h e := by
    calc
      _ = s.symm ≪≫ (H.mapIso a).symm ≪≫ (n.symm ≪≫ Q ≪≫ n) ≪≫ H.mapIso a ≪≫ s := by
        ext1
        simp [B]
      _ = _ := by
        rw [hN, schemeUnit_over_mapIso]
        ext1
        simp [actualSchemeUnitIso_restrict, H, a, s]
  have hAB : A.symm ≪≫ Q ≪≫ A = B.symm ≪≫ Q ≪≫ B := by
    let δ := A.symm ≪≫ B
    let m := A.symm ≪≫ Q ≪≫ A
    have hc := actualSchemeUnitIso_comm m δ
    have hd := congrArg (fun i => δ.inv ≫ i.hom) hc
    apply Iso.ext
    simpa only [m, δ, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] using hd.symm
  have hA : (eqv V).mapIso (actualOpenUnitIso_restrict h q) =
      b ≪≫ (A.symm ≪≫ Q ≪≫ A) ≪≫ b.symm := by
    ext1
    simp [actualOpenUnitIso_restrict, A, Q, G, d]
  apply Iso.ext
  apply (eqv V).map_injective
  change ((eqv V).mapIso (actualSchemeUnitIso_over (actualSchemeUnitIso_restrict h e))).hom =
    ((eqv V).mapIso (actualOpenUnitIso_restrict h q)).hom
  rw [schemeUnit_over_mapIso, hA, hAB, hB]

/-- The actual structure sheaf trivialization along an open immersion
is the original map on its rings of sections. -/
theorem actualRestrictUnitIso_hom_app {Y Z : Scheme.{0}} (f : Y ⟶ Z)
    [IsOpenImmersion f] (W : Y.Opens) (r : Γ(Z, f ''ᵁ W)) :
    (Scheme.Modules.restrictUnitIso f).hom.app W r = (f.appIso W).hom r := rfl

/-- The original structure-sheaf trivializations respect composition of
actual open immersions. -/
theorem actualRestrictUnitIso_comp {Y Z T : Scheme.{0}} (f : Y ⟶ Z) (g : Z ⟶ T)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    Scheme.Modules.restrictUnitIso (f ≫ g) =
      (Scheme.Modules.restrictFunctorComp f g).app (SheafOfModules.unit T.ringCatSheaf) ≪≫
        (Scheme.Modules.restrictFunctor f).mapIso (Scheme.Modules.restrictUnitIso g) ≪≫
        Scheme.Modules.restrictUnitIso f := by
  apply Iso.ext
  apply Scheme.Modules.hom_ext
  intro W
  apply ConcreteCategory.hom_ext
  intro r
  change ((f ≫ g).appIso W).hom r = _
  have hr := ConcreteCategory.congr_hom
    (congrArg Iso.hom (Scheme.Hom.comp_appIso f g W)) r
  exact hr

/-- The unit trivialization along an actual open immersion is unchanged
by representing that very same morphism with an equal expression. -/
theorem actualRestrictUnitIso_congr {Y Z : Scheme.{0}} {f g : Y ⟶ Z}
    [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) :
    Scheme.Modules.restrictUnitIso f =
      (Scheme.Modules.restrictFunctorCongr h).app (SheafOfModules.unit Z.ringCatSheaf) ≪≫
        Scheme.Modules.restrictUnitIso g := by
  subst g
  apply Iso.ext
  apply Scheme.Modules.hom_ext
  intro W
  let M : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  let a := (Scheme.Modules.restrictUnitIso f).hom.app W
  simp only [Iso.trans_hom, Iso.app_hom, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictFunctorCongr_hom_app_app, eqToHom_refl, op_id]
  change a = M.presheaf.map (𝟙 (op (f ''ᵁ W))) ≫ a
  calc
    a = 𝟙 Γ(M, f ''ᵁ W) ≫ a := (Category.id_comp a).symm
    _ = _ := congrArg (fun m => m ≫ a) (M.presheaf.map_id (op (f ''ᵁ W))).symm

end WP.AlgebraicGeometry
