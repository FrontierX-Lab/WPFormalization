import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedChildRestrictionHom
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRegluedNativePSLMarking

/-! Every simultaneous original child marking has an original ambient
oriented stabilizer lift, with the prescribed child outer classes. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory MarkedCut ConvexDomain
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (P : PeripheralSystem R.val n) (M : GeometricMarkingGroup P)
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (i₀ : Fin r)

local notation "Γ" => R.val
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "hS" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => GlobalFactory.lift l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "C" c:max => pieceDomain l.group F (z c)
local notation "Ω" c:max => pieceGroup l.group F (z c)
local notation "U" c:max => cutComponent l.group F (z c)
local notation "V" c:max => originalNativeRegluingChamber R l P κ hi hs hd hf c
local notation "I" c:max => originalNativeRegluingStabilizer R l P κ hi hs hd hf c
local notation "T" => referenceOrderedOrientedStabilizer M a

local notation "X" c:max => Space (Ω c) (C c)
local notation "p" => mappingClassOf P M

include i₀ in
/-- With the actual relative realization of the fixed child charts, the
genuine original oriented stabilizer surjects onto their full product
of mapping class groups. Its components are the intrinsic restrictions. -/
theorem exists_original_child_product_restriction_surjective
    {S : Fin (D).components → CofiniteSurfaceGroup}
  {m : Fin (D).components → ℕ} (Q : ∀ c, PeripheralSystem (S c).val (m c))
  (N : ∀ c, GeometricMarkingGroup (Q c))
  (J : ∀ c : Fin (D).components, Deck (S c).val ≃* Ω c)
  (K : Fin (D).components → ℍ ≃ₜ ℍ)
  (hK : ∀ c, IsotopicToIdentity (K c))
  (hJ : ∀ c (d : Deck (S c).val) (x : ℍ),
    K c ((d : PSL2) • x) = ((((I c) (J c d)).val : Deck Γ) : PSL2) • K c x)
  (hWords : ∀ c i,
    (∃ j, pslConjugateOrInverse (P.generator j) ((I c) (J c ((Q c).generator i))).val) ∨
    (∃ j, pslConjugateOrInverse (a j).deck ((I c) (J c ((Q c).generator i))).val))
    (hRelative : ∀ c (g : (N c).geometricAut),
      let A : MulAut (Ω c) := (J c).symm.trans (g.val.trans (J c))
      (∃ (f : X c ≃ₜ X c) (G : ℍ ≃ₜ ℍ),
        IsotopicToIdentity G ∧ MapsTo G (U c) (U c) ∧
        (∀ x : X c, x.val ∈ frontier (imageDomain (Ω c) (C c)) → f x = x) ∧
        (∀ (x : C c) (hx : G x.val ∈ C c), f (restrictedProjection _ _ x) =
          restrictedProjection _ _ ⟨G x.val,hx⟩) ∧
        ∀ (b : Ω c) x, G (b • x) = A b • G x) ∧
      ∀ j : ParabolicCuspClass (Ω c), ∃ b : Ω c,
        A (positiveCuspPrimitive (Ω c) j) = b * positiveCuspPrimitive (Ω c) j * b⁻¹) :
    let e (c : Fin (D).components) := (J c).trans (I c)
    let u (c : Fin (D).components) := originalRelativeChildAut P a hS (Q c) M (N c) (V c) (e c)
      (K c) (hK c) (hJ c) (hWords c)
    ∃ φ : T →* (∀ c : Fin (D).components, MappingClass (Q c) (N c)), Surjective φ ∧
      ∀ (k : T) (f : M.geometricAut) (_ : p f = k.val.val)
        (E : OriginalOrientedBasedCutTransport R a f.val)
        (c : Fin (D).components) (d : Deck Γ) (hd : E.chambers (V c) = d • V c),
        φ k c = (mappingClassOf (Q c) (N c)) ((u c) f E d hd) := by
  intro e u
  classical
  choose φ hφ using fun c : Fin (D).components =>
    exists_original_oriented_child_restriction P a hS i₀ (Q c) M (N c) (V c) (e c)
      (K c) (hK c) (hJ c) (hWords c) R.property.2
  let Φ : T →* (∀ c : Fin (D).components, MappingClass (Q c) (N c)) :=
    { toFun := fun k c => φ c k
      map_one' := funext fun c => (φ c).map_one
      map_mul' := fun g h => funext fun c => (φ c).map_mul g h }
  refine ⟨Φ,?_,fun k f hf E c d hd => hφ c k f hf E d hd⟩
  intro y
  have hRep (c : Fin (D).components) : ∃ g : (N c).geometricAut, (mappingClassOf (Q c) (N c)) g = y c := by
    let : (N c).inner.Normal := (N c).inner_normal
    exact QuotientGroup.mk_surjective (y c)
  choose g hg using hRep
  let A (c : Fin (D).components) : MulAut (Ω c) := (J c).symm.trans ((g c).val.trans (J c))
  have hAct (c : Fin (D).components) := (hRelative c (g c)).1
  have hCusp (c : Fin (D).components) := (hRelative c (g c)).2
  obtain ⟨_,G,E,hG,_,hDeck,_,hCut,hP,hLocal⟩ :=
    OppositeRegluing.exists_original_reglued_family_preserving_oriented_classes l.group κ hi hs hd hf β
      A hAct hCusp
  have hNoncyc (c : Fin (D).components) : ¬IsCyclic (componentStabilizer Γ a (V c)) :=
    original_marked_chamber_stabilizer_noncyclic Γ a (V c) (S c) (e c)
  obtain ⟨hGeom,B,hB⟩ :=
    exists_original_native_reglued_marking_restriction R l P κ hi hs hd hf i₀ E G hG hDeck hCut hP A hLocal hNoncyc
  let f : M.geometricAut := ⟨_,(M.geometric_mem _).mpr hGeom⟩
  have hWord (j : Fin r) : pslConjugateOrInverse (a j).deck (f.val (a j).deck) :=
    ⟨B.conjugator j,Or.inl (B.word j)⟩
  let k₀ : referenceOrderedTupleStabilizer M (fun j => (a j).deck) :=
    ⟨p f,(markingClassOf_mem_referenceOrderedTupleStabilizer M (fun j => (a j).deck) f).mpr hWord⟩
  have hFix : k₀ ∈ T := by
    change (fun j => k₀.val • ConjClasses.mk (a j).deck) = fun j => ConjClasses.mk (a j).deck
    funext j
    change p f • ConjClasses.mk (a j).deck = _
    rw [markingClassOf_conjClass]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr ((isConj_iff.mpr ⟨B.conjugator j,(B.word j).symm⟩).symm)
  let k : T := ⟨k₀,hFix⟩
  refine ⟨k,funext fun c => ?_⟩
  obtain ⟨d,hd,hR⟩ := hB c
  change φ c k = y c
  rw [hφ c k f rfl B d hd,←hg c]
  congr 1
  apply Subtype.ext
  apply MulEquiv.ext
  intro b
  change (e c).symm ((originalRelativeChamberMarking Γ a f.val B.chambers B.equivariant
    (V c) d hd) ((e c) b)) = (g c).val b
  rw [hR]
  apply (e c).injective
  rw [(e c).apply_symm_apply]
  change (I c) ((A c) ((I c).symm ((I c) ((J c) b)))) = (I c) ((J c) ((g c).val b))
  rw [(I c).symm_apply_apply]
  change (I c) ((J c) ((g c).val ((J c).symm ((J c) b)))) = _
  rw [(J c).symm_apply_apply]

end WP.V5.Local.CutTree
