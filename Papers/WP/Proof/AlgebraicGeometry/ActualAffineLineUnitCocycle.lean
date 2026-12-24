import Papers.WP.Proof.AlgebraicGeometry.AffineLineCoactionEffectiveDescent
import Mathlib.RingTheory.TensorProduct.Maps

/-! A normalized Čech transition unit on a trivial affine cover line
gives its actual faithfully flat module descent coaction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TensorProduct

namespace WP.AlgebraicGeometry

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

private abbrev Pair (R B : Type) [CommRing R] [CommRing B] [Algebra R B] := B ⊗[R] B

private abbrev Triple (R B : Type) [CommRing R] [CommRing B] [Algebra R B] :=
  B ⊗[R] (B ⊗[R] B)

/-- Pull the transition coefficient back along the first two projections. -/
def affineLineCech₁₂ : Pair R B →ₐ[R] Triple R B :=
  Algebra.TensorProduct.map (AlgHom.id R B)
    (Algebra.TensorProduct.includeLeft (R := R) (S := R))

/-- Pull the transition coefficient back along the first and last projections. -/
def affineLineCech₁₃ : Pair R B →ₐ[R] Triple R B :=
  Algebra.TensorProduct.map (AlgHom.id R B) Algebra.TensorProduct.includeRight

/-- Pull the transition coefficient back along the last two projections. -/
def affineLineCech₂₃ : Pair R B →ₐ[R] Triple R B :=
  Algebra.TensorProduct.includeRight

/-- Restrict the transition coefficient to the actual diagonal of the cover. -/
def affineLineCechDiagonal : Pair R B →ₐ[R] B :=
  Algebra.TensorProduct.lift (AlgHom.id R B) (AlgHom.id R B) fun x y => Commute.all x y

private abbrev extScalars (f : R →+* B) := ModuleCat.extendScalars f

private abbrev resScalars (f : R →+* B) := ModuleCat.restrictScalars f

private abbrev extAdj (f : R →+* B) := ModuleCat.extendRestrictScalarsAdj f

private abbrev coverLine := ModuleCat.of B B

private abbrev coverComonad (f : R →+* B) := (extAdj f).toComonad

private def coverFrameScaling (v : Bˣ) : coverLine (B := B) ≅ coverLine (B := B) :=
  (v.mulRightLinearEquiv B).toModuleIso

omit [Algebra R B] in
private theorem coverFrameScaling_onPair (f : R →+* B) (v : Bˣ) :
    letI : Algebra R B := f.toAlgebra
    ∀ t : Pair R B, (coverComonad f : ModuleCat B ⥤ ModuleCat B).map
        (coverFrameScaling v).hom t = t * ((1 : B) ⊗ₜ[R] (v : B)) := by
  dsimp only
  let : Algebra R B := f.toAlgebra
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    change (extScalars f).map ((resScalars f).map (coverFrameScaling v).hom)
      (x ⊗ₜ[R] y) = _
    rw [ModuleCat.ExtendScalars.map_tmul]
    change x ⊗ₜ[R] (y * (v : B)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]

omit [Algebra R B] in
private def unitCoactionMap (f : R →+* B) :
    letI : Algebra R B := f.toAlgebra
    Pair R B → (coverLine (B := B) ⟶ (coverComonad f : ModuleCat B ⥤ ModuleCat B).obj
      (coverLine (B := B))) := by
  letI : Algebra R B := f.toAlgebra
  intro b
  exact ModuleCat.ofHom (LinearMap.toSpanSingleton B (Pair R B) b)

omit [Algebra R B] in
private theorem unitCoactionMap_apply (f : R →+* B) :
    letI : Algebra R B := f.toAlgebra
    ∀ (b : Pair R B) (x : B), unitCoactionMap f b x = x • b := by
  dsimp only
  let : Algebra R B := f.toAlgebra
  intros
  rfl

omit [Algebra R B] in
private theorem unitCounit_apply (f : R →+* B) :
    letI : Algebra R B := f.toAlgebra
    ∀ b : Pair R B, (coverComonad f).ε.app (coverLine (B := B)) b =
      affineLineCechDiagonal b := by
  dsimp only
  let : Algebra R B := f.toAlgebra
  intro b
  induction b using TensorProduct.inductionOn with
  | tmul x y =>
    change (extAdj f).counit.app (coverLine (B := B)) (x ⊗ₜ[R] y) =
      affineLineCechDiagonal (x ⊗ₜ[R] y)
    have hOne : (extAdj f).counit.app (coverLine (B := B)) ((1 : B) ⊗ₜ[R] y) = y :=
      ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul f (coverLine (B := B)) y
    have hx : x ⊗ₜ[R] y = x • ((1 : B) ⊗ₜ[R] y) := by simp [TensorProduct.smul_tmul']
    have hValue := congrArg (fun z => (extAdj f).counit.app (coverLine (B := B)) z) hx
    rw [hValue, map_smul]
    erw [hOne]
    simp [affineLineCechDiagonal, smul_eq_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Algebra R B] in
private theorem unitComultiplication_apply (f : R →+* B) :
    letI : Algebra R B := f.toAlgebra
    ∀ b : Pair R B, (coverComonad f).δ.app (coverLine (B := B)) b = affineLineCech₁₃ b := by
  dsimp only
  let : Algebra R B := f.toAlgebra
  intro b
  induction b using TensorProduct.inductionOn with
  | tmul x y =>
    change (extScalars f).map ((extAdj f).unit.app ((resScalars f).obj (coverLine (B := B))))
      (x ⊗ₜ[R] y) = affineLineCech₁₃ (x ⊗ₜ[R] y)
    rw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
    simp [affineLineCech₁₃]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Algebra R B] in
private theorem unitDoubleCoaction_apply (f : R →+* B) :
    letI : Algebra R B := f.toAlgebra
    ∀ b t : Pair R B,
      (coverComonad f : ModuleCat B ⥤ ModuleCat B).map (unitCoactionMap f b) t =
        affineLineCech₁₂ t * affineLineCech₂₃ b := by
  dsimp only
  let : Algebra R B := f.toAlgebra
  intro b t
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    change (extScalars f).map ((resScalars f).map (unitCoactionMap f b)) (x ⊗ₜ[R] y) =
      affineLineCech₁₂ (x ⊗ₜ[R] y) * affineLineCech₂₃ b
    rw [ModuleCat.ExtendScalars.map_tmul]
    change x ⊗ₜ[R] (y • b) = _
    simp [affineLineCech₁₂, affineLineCech₂₃, Algebra.smul_def,
      Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]

omit [Algebra R B] in
private def affineLineCoactionOfRingHomUnit (f : R →+* B) :
    letI : Algebra R B := f.toAlgebra
    ∀ u : (Pair R B)ˣ, affineLineCechDiagonal (u : Pair R B) = 1 →
      affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
        affineLineCech₁₃ (u : Pair R B) → {D : (coverComonad f).Coalgebra // D.A = coverLine} := by
  letI : Algebra R B := f.toAlgebra
  intro u hdiag htriple
  refine ⟨{
    A := coverLine (B := B)
    a := unitCoactionMap f (u : Pair R B)
    counit := ?_
    coassoc := ?_ }, rfl⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (coverComonad f).ε.app (coverLine (B := B))
      (unitCoactionMap f (u : Pair R B) (1 : B)) = (1 : B)
    rw [unitCoactionMap_apply, one_smul, unitCounit_apply, hdiag]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (coverComonad f).δ.app (coverLine (B := B))
      (unitCoactionMap f (u : Pair R B) (1 : B)) =
      (coverComonad f : ModuleCat B ⥤ ModuleCat B).map
        (unitCoactionMap f (u : Pair R B)) (unitCoactionMap f (u : Pair R B) (1 : B))
    rw [unitCoactionMap_apply, one_smul, unitComultiplication_apply,
      unitDoubleCoaction_apply, htriple]

omit [Algebra R B] in
private abbrev affineLineFrameIso {f : R →+* B}
    (A A' : {D : (coverComonad f).Coalgebra // D.A = coverLine}) (v : Bˣ) :=
  {e : A.val ≅ A'.val //
    (eqToIso A.property).inv ≫ e.hom.f ≫ (eqToIso A'.property).hom = (coverFrameScaling v).hom}

omit [Algebra R B] in
private def affineLineCoactionOfRingHomUnit_changeFrame (f : R →+* B) :
    letI : Algebra R B := f.toAlgebra
    ∀ (u u' : (Pair R B)ˣ)
      (hdiag : affineLineCechDiagonal (u : Pair R B) = 1)
      (htriple : affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
        affineLineCech₁₃ (u : Pair R B))
      (hdiag' : affineLineCechDiagonal (u' : Pair R B) = 1)
      (htriple' : affineLineCech₁₂ (u' : Pair R B) * affineLineCech₂₃ (u' : Pair R B) =
        affineLineCech₁₃ (u' : Pair R B))
      (v : Bˣ), (u : Pair R B) * ((1 : B) ⊗ₜ[R] (v : B)) =
          ((v : B) ⊗ₜ[R] (1 : B)) * (u' : Pair R B) →
      affineLineFrameIso (affineLineCoactionOfRingHomUnit f u hdiag htriple)
        (affineLineCoactionOfRingHomUnit f u' hdiag' htriple') v := by
  letI : Algebra R B := f.toAlgebra
  intro u u' hdiag htriple hdiag' htriple' v hv
  refine ⟨Comonad.Coalgebra.isoMk (coverFrameScaling v) ?_, rfl⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (coverComonad f : ModuleCat B ⥤ ModuleCat B).map (coverFrameScaling v).hom
      (unitCoactionMap f (u : Pair R B) (1 : B)) =
    unitCoactionMap f (u' : Pair R B) ((coverFrameScaling v).hom (1 : B))
  rw [unitCoactionMap_apply, one_smul, coverFrameScaling_onPair, unitCoactionMap_apply]
  change (u : Pair R B) * ((1 : B) ⊗ₜ[R] (v : B)) = (1 * (v : B)) • (u' : Pair R B)
  simpa only [one_mul, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] using hv

omit [Algebra R B] in
private abbrev affineLineCoactionProvider (f : R →+* B) (a : Algebra R B) :=
  letI : Algebra R B := a
  ∀ u : (Pair R B)ˣ, affineLineCechDiagonal (u : Pair R B) = 1 →
    affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
      affineLineCech₁₃ (u : Pair R B) → {D : (coverComonad f).Coalgebra // D.A = coverLine}

omit [Algebra R B] in
private abbrev affineLineFrameTransition (f : R →+* B) (a : Algebra R B)
    (D : affineLineCoactionProvider f a) :=
  letI : Algebra R B := a
  ∀ (u u' : (Pair R B)ˣ)
    (d : affineLineCechDiagonal (u : Pair R B) = 1)
    (c : affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
      affineLineCech₁₃ (u : Pair R B))
    (d' : affineLineCechDiagonal (u' : Pair R B) = 1)
    (c' : affineLineCech₁₂ (u' : Pair R B) * affineLineCech₂₃ (u' : Pair R B) =
      affineLineCech₁₃ (u' : Pair R B))
    (v : Bˣ), (u : Pair R B) * ((1 : B) ⊗ₜ[R] (v : B)) =
        ((v : B) ⊗ₜ[R] (1 : B)) * (u' : Pair R B) →
    affineLineFrameIso (D u d c) (D u' d' c') v

omit [Algebra R B] in
private abbrev affineLinePairIso (f : R →+* B) (a : Algebra R B) :=
  letI : Algebra R B := a
  (coverComonad f : ModuleCat B ⥤ ModuleCat B).obj coverLine ≅ ModuleCat.of B (Pair R B)

omit [Algebra R B] in
private abbrev affineLineUnitReadout (f : R →+* B) (a : Algebra R B) (e : affineLinePairIso f a) :=
  letI : Algebra R B := a
  ∀ x : B,
    e.hom ((extAdj f).unit.app ((resScalars f).obj (coverLine (B := B))) x) = (1 : B) ⊗ₜ[R] x

omit [Algebra R B] in
private abbrev affineLineCoactionReadout (f : R →+* B) (a : Algebra R B)
    (D : affineLineCoactionProvider f a) (e : affineLinePairIso f a) :=
  letI : Algebra R B := a
  ∀ (u : (Pair R B)ˣ) (d : affineLineCechDiagonal (u : Pair R B) = 1)
    (c : affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
      affineLineCech₁₃ (u : Pair R B)) (x : B),
    let C := D u d c
    let carrier := eqToIso C.property
    e.hom ((coverComonad f : ModuleCat B ⥤ ModuleCat B).map carrier.hom
      (C.val.a (carrier.inv x))) = x • (u : Pair R B)

omit [Algebra R B] in
private structure AffineLineCoactionRealization (f : R →+* B) (a : Algebra R B) where
  coaction : affineLineCoactionProvider f a
  frameTransition : affineLineFrameTransition f a coaction
  pairIso : affineLinePairIso f a
  unitReadout : affineLineUnitReadout f a pairIso
  readout : affineLineCoactionReadout f a coaction pairIso

omit [Algebra R B] in
private def affineLineCoactionModel (f : R →+* B) :
    AffineLineCoactionRealization f f.toAlgebra where
  coaction := affineLineCoactionOfRingHomUnit f
  frameTransition := affineLineCoactionOfRingHomUnit_changeFrame f
  pairIso := Iso.refl _
  unitReadout := fun _ => rfl
  readout := by
    let : Algebra R B := f.toAlgebra
    intro u d c x
    let T : ModuleCat B ⥤ ModuleCat B := coverComonad f
    let F := T.obj (coverLine (B := B))
    have h := congrArg (fun m : F ⟶ F => m (unitCoactionMap f u.val x))
      (T.map_id (coverLine (B := B)))
    exact h.trans (unitCoactionMap_apply f u.val x)

private def affineLineCoactionOriginalModel :
    AffineLineCoactionRealization (algebraMap R B) ‹Algebra R B› := by
  have H := affineLineCoactionModel (algebraMap R B)
  rw [toAlgebra_algebraMap] at H
  exact H

variable [Module.FaithfullyFlat R B]

/-- The actual Čech cocycle and diagonal conditions give a coalgebra on
the literal trivial cover line. -/
def affineLineCoactionOfCechUnit (u : (Pair R B)ˣ)
    (hdiag : affineLineCechDiagonal (u : Pair R B) = 1)
    (htriple : affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
      affineLineCech₁₃ (u : Pair R B)) :
    {D : AffineModuleCoactionDatum R B // D.A = ModuleCat.of B B} := by
  change {D : (coverComonad (algebraMap R B)).Coalgebra // D.A = coverLine}
  exact affineLineCoactionOriginalModel.coaction u hdiag htriple

/-- Identify the actual cofree coefficient of the cover line with the
literal affine tensor pair for the original algebra. -/
def affineLineCoverPairIso :
    (coverComonad (algebraMap R B) : ModuleCat B ⥤ ModuleCat B).obj coverLine ≅
      ModuleCat.of B (Pair R B) :=
  affineLineCoactionOriginalModel.pairIso

omit [Module.FaithfullyFlat R B] in
/-- In the same literal affine tensor pair, the adjunction unit
is inclusion in the second tensor factor. -/
theorem affineLineCoverPairIso_adjunctionUnit (x : B) :
    (affineLineCoverPairIso (R := R) (B := B)).hom
      ((extAdj (algebraMap R B)).unit.app
        ((resScalars (algebraMap R B)).obj (ModuleCat.of B B)) x) = (1 : B) ⊗ₜ[R] x :=
  affineLineCoactionOriginalModel.unitReadout x

/-- The coaction of the original Čech unit is multiplication by that
unit after scalar inclusion on the first tensor factor. -/
theorem affineLineCoactionOfCechUnit_apply (u : (Pair R B)ˣ)
    (hdiag : affineLineCechDiagonal (u : Pair R B) = 1)
    (htriple : affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
      affineLineCech₁₃ (u : Pair R B)) (x : B) :
    let D := affineLineCoactionOfCechUnit u hdiag htriple
    let carrier := eqToIso D.property
    (affineLineCoverPairIso (R := R) (B := B)).hom
      ((coverComonad (algebraMap R B) : ModuleCat B ⥤ ModuleCat B).map carrier.hom
        (D.val.a (carrier.inv x))) = x • (u : Pair R B) :=
  affineLineCoactionOriginalModel.readout u hdiag htriple x

/-- A unit change of the original cover frame identifies the two
actual coalgebras when its two pullbacks intertwine their Čech units. -/
def affineLineCoactionOfCechUnit_changeFrame (u u' : (Pair R B)ˣ)
    (hdiag : affineLineCechDiagonal (u : Pair R B) = 1)
    (htriple : affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
      affineLineCech₁₃ (u : Pair R B))
    (hdiag' : affineLineCechDiagonal (u' : Pair R B) = 1)
    (htriple' : affineLineCech₁₂ (u' : Pair R B) * affineLineCech₂₃ (u' : Pair R B) =
      affineLineCech₁₃ (u' : Pair R B))
    (v : Bˣ) (hv : (u : Pair R B) * ((1 : B) ⊗ₜ[R] (v : B)) =
      ((v : B) ⊗ₜ[R] (1 : B)) * (u' : Pair R B)) :
    (affineLineCoactionOfCechUnit u hdiag htriple).val ≅
      (affineLineCoactionOfCechUnit u' hdiag' htriple').val := by
  let e := affineLineCoactionOriginalModel.frameTransition u u' hdiag htriple hdiag' htriple' v hv
  exact e.val

/-- The comparison acts on the literal cover line by the supplied
unit, with the original identifications of both carrier modules. -/
theorem affineLineCoactionOfCechUnit_changeFrame_carrier (u u' : (Pair R B)ˣ)
    (hdiag : affineLineCechDiagonal (u : Pair R B) = 1)
    (htriple : affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
      affineLineCech₁₃ (u : Pair R B))
    (hdiag' : affineLineCechDiagonal (u' : Pair R B) = 1)
    (htriple' : affineLineCech₁₂ (u' : Pair R B) * affineLineCech₂₃ (u' : Pair R B) =
      affineLineCech₁₃ (u' : Pair R B))
    (v : Bˣ) (hv : (u : Pair R B) * ((1 : B) ⊗ₜ[R] (v : B)) =
      ((v : B) ⊗ₜ[R] (1 : B)) * (u' : Pair R B)) :
    let A := affineLineCoactionOfCechUnit u hdiag htriple
    let A' := affineLineCoactionOfCechUnit u' hdiag' htriple'
    let e := affineLineCoactionOfCechUnit_changeFrame u u' hdiag htriple hdiag' htriple' v hv
    (eqToIso A.property).inv ≫ e.hom.f ≫ (eqToIso A'.property).hom =
      (v.mulRightLinearEquiv B).toModuleIso.hom :=
  let e := affineLineCoactionOriginalModel.frameTransition u u' hdiag htriple hdiag' htriple' v hv
  e.property

/-- Recover the actual line module on the base and its frame on the
cover from the normalized étale transition. -/
def recoveredAffineLineOfCechUnit (u : (Pair R B)ˣ)
    (hdiag : affineLineCechDiagonal (u : Pair R B) = 1)
    (htriple : affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
      affineLineCech₁₃ (u : Pair R B)) : ModuleCat R :=
  recoveredAffineModule (affineLineCoactionOfCechUnit u hdiag htriple).val

/-- A compatible change of cover frame induces an isomorphism of the
two recovered coefficient modules over the same original base. -/
def recoveredAffineLineOfCechUnit_changeFrame (u u' : (Pair R B)ˣ)
    (hdiag : affineLineCechDiagonal (u : Pair R B) = 1)
    (htriple : affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
      affineLineCech₁₃ (u : Pair R B))
    (hdiag' : affineLineCechDiagonal (u' : Pair R B) = 1)
    (htriple' : affineLineCech₁₂ (u' : Pair R B) * affineLineCech₂₃ (u' : Pair R B) =
      affineLineCech₁₃ (u' : Pair R B))
    (v : Bˣ) (hv : (u : Pair R B) * ((1 : B) ⊗ₜ[R] (v : B)) =
      ((v : B) ⊗ₜ[R] (1 : B)) * (u' : Pair R B)) :
    recoveredAffineLineOfCechUnit u hdiag htriple ≅
      recoveredAffineLineOfCechUnit u' hdiag' htriple' :=
  recoveredAffineModule_mapIso _
    (affineLineCoactionOfCechUnit_changeFrame u u' hdiag htriple hdiag' htriple' v hv)

/-- The recovered actual line extends to the literal trivial cover line. -/
def recoveredAffineLineOfCechUnit_linearEquiv (u : (Pair R B)ˣ)
    (hdiag : affineLineCechDiagonal (u : Pair R B) = 1)
    (htriple : affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
      affineLineCech₁₃ (u : Pair R B)) :
    (B ⊗[R] recoveredAffineLineOfCechUnit u hdiag htriple) ≃ₗ[B] B := by
  let D := affineLineCoactionOfCechUnit u hdiag htriple
  exact (recoveredAffineModule_linearEquiv D.val).trans (eqToIso D.property).toLinearEquiv

/-- Faithfully flat effective descent gives finite presentation,
projectivity and rank one at each actual prime of the base. -/
theorem recoveredAffineLineOfCechUnit_lineProperties (u : (Pair R B)ˣ)
    (hdiag : affineLineCechDiagonal (u : Pair R B) = 1)
    (htriple : affineLineCech₁₂ (u : Pair R B) * affineLineCech₂₃ (u : Pair R B) =
      affineLineCech₁₃ (u : Pair R B)) :
    let M := recoveredAffineLineOfCechUnit u hdiag htriple
    Module.FinitePresentation R M ∧ Module.Projective R M ∧
      (∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = 1) := by
  let e := recoveredAffineLineOfCechUnit_linearEquiv u hdiag htriple
  let : Module.FinitePresentation B _ := e.finitePresentation_iff.mpr inferInstance
  let : Module.Flat B _ := Module.Flat.of_linearEquiv e
  refine affineModule_lineProperties_of_faithfullyFlat (S := B) (R := R) fun q => ?_
  let := q.nontrivial
  exact (congrFun (Module.rankAtStalk_eq_of_equiv e) q).trans
    (congrFun (Module.rankAtStalk_self (R := B)) q)

end WP.AlgebraicGeometry
