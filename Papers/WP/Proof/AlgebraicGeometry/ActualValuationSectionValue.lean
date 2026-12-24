import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePushforwardAdjointSections
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameAdjoint
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePullbackSections

/-! Scalar readout of a section along an arbitrary field-valued point,
including a factorization through another scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic

private abbrev topModule {T : CommRingCat.{0}} (N : (Spec T).Modules) :
    Module T Γ(N,⊤) := inferInstance

local instance topModule' {L : Type} [CommRing L] (N : (Spec (CommRingCat.of L)).Modules) :
    Module L Γ(N,⊤) := topModule N

private abbrev readModule {T : CommRingCat.{0}} (N : (Spec T).Modules) := Γ(N,⊤) →ₗ[T] T

/-- A linear functional on sections over the test field. -/
abbrev Reader {L : Type} [CommRing L] (N : (Spec (CommRingCat.of L)).Modules) :=
  readModule N

variable {L : Type} [CommRing L] {X Y : Scheme.{0}} {P : X.Modules} {Q : Y.Modules}
  {N : (Spec (CommRingCat.of L)).Modules} (τ : Reader N)
  (f : Spec (CommRingCat.of L) ⟶ X) (b : (Scheme.Modules.pullback f).obj P ≅ N)

/-- The value in a chosen frame of the actual pullback at an affine point. -/
def value {U : X.Opens} (e : f ⁻¹ᵁ U = ⊤) (x : Γ(P,U)) : L :=
  τ (affinePushforwardAdjointTop f
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) b.hom) e x)

theorem value_add {U : X.Opens} (e : f ⁻¹ᵁ U = ⊤) (x y : Γ(P,U)) :
    value τ f b e (x + y) = value τ f b e x + value τ f b e y := by
  unfold value affinePushforwardAdjointTop
  rw [map_add,map_add,map_add]

theorem value_smul {U : X.Opens} (e : f ⁻¹ᵁ U = ⊤) (r : Γ(X,U)) (x : Γ(P,U)) :
    value τ f b e (r • x) = affineTargetSectionMap f e r * value τ f b e x := by
  unfold value
  rw [affinePushforwardAdjointTop_smul,map_smul,smul_eq_mul]

theorem value_restrict {U V : X.Opens} (i : V ≤ U)
    (eU : f ⁻¹ᵁ U = ⊤) (eV : f ⁻¹ᵁ V = ⊤) (x : Γ(P,U)) :
    value τ f b eV (P.presheaf.map (homOfLE i).op x) = value τ f b eU x :=
  congrArg τ (affinePushforwardAdjointTop_restrict f _ i eU eV x)

section Composite

variable (g : Y ⟶ X) (a : (Scheme.Modules.pullback g).obj P ≅ Q)
    (s : Spec (CommRingCat.of L) ⟶ Y) (d : (Scheme.Modules.pullback s).obj Q ≅ N)

/-- The same composite identification that acts on all powers of the line. -/
abbrev composite := ((Scheme.Modules.pullbackComp s g).app P).symm ≪≫
    (Scheme.Modules.pullback s).mapIso a ≪≫ d

private theorem adjoint_comp (U : X.Opens) (x : Γ(P,U)) :
    let r := ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _) a.hom
    let t := ((Scheme.Modules.pullbackPushforwardAdjunction s).homEquiv _ _) d.hom
    (((Scheme.Modules.pullbackPushforwardAdjunction (s ≫ g)).homEquiv _ _)
      (composite g a s d).hom).app U x = t.app (g ⁻¹ᵁ U) (r.app U x) := by
  intro r t
  change ((Scheme.Modules.pullbackPushforwardAdjunction (s ≫ g)).homEquiv _ _
    ((Scheme.Modules.pullbackComp s g).inv.app P ≫
      (Scheme.Modules.pullback s).map a.hom ≫ d.hom)).app U x = _
  rw [actualModulePullbackAdjoint_comp s g, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, Category.assoc]
  change (r ≫ (Scheme.Modules.pushforward g).map t ≫
    (Scheme.Modules.pushforwardComp s g).hom.app N).app U x = _
  simp only [schemeHom_comp_apply, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app]
  rfl

theorem value_comp {U : X.Opens} {W : Y.Opens} (k : W ≤ g ⁻¹ᵁ U)
    (eU : (s ≫ g) ⁻¹ᵁ U = ⊤) (eW : s ⁻¹ᵁ W = ⊤) (x : Γ(P,U)) :
    let y := (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _) a.hom).app U x
    value τ (s ≫ g) (composite g a s d) eU x =
      value τ s d eW (Q.presheaf.map (homOfLE k).op y) := by
  intro y
  rw [value_restrict τ s d k (show s ⁻¹ᵁ g ⁻¹ᵁ U = ⊤ from eU) eW y]
  unfold value affinePushforwardAdjointTop
  rw [adjoint_comp g a s d U x]
  rfl

theorem point_comp {U : X.Opens} {W : Y.Opens} (k : W ≤ g ⁻¹ᵁ U)
    (eU : (s ≫ g) ⁻¹ᵁ U = ⊤) (eW : s ⁻¹ᵁ W = ⊤)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) :
    g.appLE U W k ≫ affineTargetSectionMap s eW = affineTargetSectionMap (s ≫ g) eU := by
  apply Spec.map_injective
  apply (cancel_mono hU.fromSpec).mp
  rw [Spec.map_comp,Category.assoc,hU.SpecMap_appLE_fromSpec g hW k,← Category.assoc,
    specMap_affineTargetSectionMap,specMap_affineTargetSectionMap]

end Composite

section Frames

private abbrev OU {X : Scheme.{0}} (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)
private abbrev Z (L : Type) [CommRing L] := Spec (CommRingCat.of L)

/-- Read an arbitrary frame covering the test point as a linear map over
the original affine ground. -/
def readout {U : (Z L).Opens} (u : N.over U ≅ OU U) (h : ⊤ ≤ U) :
    Reader N where
  toFun x := (Scheme.ΓSpecIso (CommRingCat.of L)).hom (actualOpenFrameSections u h x)
  map_add' x y := by rw [map_add,map_add]
  map_smul' r x := by
    change (Scheme.ΓSpecIso (CommRingCat.of L)).hom (actualOpenFrameSections u h (r • x)) =
      r * (Scheme.ΓSpecIso (CommRingCat.of L)).hom (actualOpenFrameSections u h x)
    have ht : (Z L).presheaf.map (⊤ : (Z L).Opens).leTop.op = 𝟙 _ := by
      rw [show (⊤ : (Z L).Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _]
      exact (Z L).presheaf.map_id _
    rw [Scheme.Modules.smul_Spec_def,ht,map_smul,smul_eq_mul,map_mul]
    exact congrArg (· * _) (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso (CommRingCat.of L)).inv_hom_id r)

theorem readout_pullback {ι : Type} (O : ι → X.Opens)
    (D : ∀ i, P.over (O i) ≅ OU (O i)) (hO : iSup O = ⊤)
    {i : ι} {W : X.Opens} (k : W ≤ O i) (e : f ⁻¹ᵁ W = ⊤)
    (h : ⊤ ≤ f ⁻¹ᵁ O i) (x : Γ(P,W)) :
    value (readout (actualRankOneFrame_pullback O D f b hO i) h) f b e x =
      affineTargetSectionMap f e (actualOpenFrameSections (D i) k x) := by
  let u := actualRankOneFrame_pullback O D f b hO i
  let r : Γ(N,f ⁻¹ᵁ W) :=
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) b.hom).val.app (op W) x
  let j : ⊤ ≤ f ⁻¹ᵁ W := e.symm.le
  have hw : actualOpenFrameSections u (f.preimage_mono k) r =
      f.app W (actualOpenFrameSections (D i) k x) :=
    actualRankOneFrame_pullback_sections O D f b hO k x
  have h' := actualOpenFrameSections_restrict u (f.preimage_mono k) j r
  rw [hw] at h'
  rw [affineTargetSectionMap_eq_app_transport]
  exact congrArg ((Scheme.ΓSpecIso (CommRingCat.of L)).hom) h'

theorem readout_pair {U V : (Z L).Opens} (u : N.over U ≅ OU U) (v : N.over V ≅ OU V)
    (hu : ⊤ ≤ U) (hv : ⊤ ≤ V) (x : Γ(N,⊤)) :
    readout u hu x = (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (actualOpenFrameSections u hu ((actualOpenFrameSections v hv).symm 1)) *
        readout v hv x := by
  let E := actualOpenFrameSections u hu
  let F := actualOpenFrameSections v hv
  have h : x = F x • F.symm 1 := by
    rw [← map_smul,smul_eq_mul,mul_one,LinearEquiv.symm_apply_apply]
  have he : E x = E (F.symm 1) * F x :=
    (congrArg E h).trans ((E.map_smul _ _).trans (mul_comm _ _))
  exact (congrArg ((Scheme.ΓSpecIso (CommRingCat.of L)).hom) he).trans (map_mul _ _ _)

theorem readout_transition {ι : Type} (O : ι → (Z L).Opens)
    (D : ∀ i, N.over (O i) ≅ OU (O i)) {i j : ι}
    (hi : ⊤ ≤ O i) (hj : ⊤ ≤ O j) (x : Γ(N,⊤)) :
    readout (D i) hi x = (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      ((Z L).presheaf.map (homOfLE (le_inf hi hj)).op
        (actualOpenFrameTransition O D i j : Γ(Z L,O i ⊓ O j))) * readout (D j) hj x := by
  exact (congrArg ((Scheme.ΓSpecIso (CommRingCat.of L)).hom)
    (actualOpenFrameTransition_sections O D hi hj x)).trans (map_mul _ _ _)

end Frames

end WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic
