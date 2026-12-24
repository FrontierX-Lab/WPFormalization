import Papers.WP.Proof.AlgebraicGeometry.ActualStableForgetPointGeometry

/-! The actual lifts of a test to the one-marked stack, modulo vertical marked isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver S g n
private abbrev W (g : ℕ) := StableCurveWithSection S g

variable {g : ℕ} (h : 2 < 2 * g)

namespace StableMarkedFamilyOver

private abbrev Q := forgetPoint h

variable (Y : M g 0)

/-- The locally Noetherian slice of the base of Y. -/
def forgetPointTests : ObjectProperty (Over Y.base) := fun t => IsLocallyNoetherian t.left

/-- The original family viewed as a test of the base. -/
def forgetPointCurve : (forgetPointTests Y).FullSubcategory :=
  ⟨Over.mk Y.family.prestable.projection,(diagonalSection Y).family.noetherian⟩

private abbrev C := (forgetPointTests Y).FullSubcategory

private instance (t : C Y) : IsLocallyNoetherian t.obj.left := t.property

/-- A lift is an actual marked family on the given test and a Cartesian arrow
to the original unmarked family after stabilization. -/
structure ForgetPointLift (t : C Y) where
  family : StableMarkedCurveFamily t.obj.left g 1
  arrow : (Q h).obj (asTest (t.obj.hom ≫ Y.ground) family) ⟶ Y
  base_eq : arrow.baseMap = t.obj.hom

namespace ForgetPointLift

variable {h Y} {t t' : C Y} (A : ForgetPointLift h Y t)

/-- The lift with its specified comparison to the original unmarked family. -/
def marked : markedOverCurve h Y := CostructuredArrow.mk A.arrow

/-- The relative image of the mark lies on the original curve over the chosen test. -/
def point : t ⟶ forgetPointCurve Y :=
  ObjectProperty.homMk (Over.homMk (retainedTest h Y A.marked)
    ((retainedTest_projection h Y A.marked).trans A.base_eq))

/-- The equivalence relation uses isomorphisms in the marked fibre that lie over
the identity of the test, including compatibility with the stabilizing arrow. -/
def Related (B : ForgetPointLift h Y t) : Prop :=
  ∃ e : A.marked ≅ B.marked, e.hom.left.baseMap = 𝟙 t.obj.left

/-- Two lifts coincide on the retained point exactly when they are vertically isomorphic. -/
theorem related_iff (B : ForgetPointLift h Y t) : A.Related B ↔ A.point = B.point := by
  constructor
  · rintro ⟨e,he⟩
    have hn := retainedTest_naturality h Y e.hom
    rw [he] at hn
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    exact hn.symm.trans (Category.id_comp _)
  · intro he
    let P := universalPointFunctor h Y
    let _ := universalPointFunctor_isEquivalence_all h Y
    have hp : retainedTest h Y A.marked = retainedTest h Y B.marked :=
      congrArg (fun f => f.hom.left) he
    let e : P.obj A.marked ≅ P.obj B.marked :=
      (universalPointTests Y).isoMk (Over.isoMk (Iso.refl t.obj.left)
        ((Category.id_comp _).trans hp.symm))
    refine ⟨P.preimageIso e, ?_⟩
    exact congrArg (fun f => f.hom.left) (P.map_preimage e.hom)

variable (h Y t)

/-- Vertical marked isomorphism on the original lifting problem. -/
def vertical : Setoid (ForgetPointLift h Y t) where
  r := Related
  iseqv := by
    constructor
    · exact fun a => (related_iff a a).2 rfl
    · exact fun {a b} e => (related_iff b a).2 ((related_iff a b).1 e).symm
    · exact fun {a b c} e f => (related_iff a c).2
        (((related_iff a b).1 e).trans ((related_iff b c).1 f))

/-- The actual quotient by vertical isomorphism. -/
abbrev Classes := Quotient (vertical h Y t)

/-- Evaluation on the retained marking descends to vertical isomorphism classes. -/
def evaluate : Classes h Y t → (t ⟶ forgetPointCurve Y) :=
  Quotient.lift point (fun a b hab => (related_iff a b).1 hab)

theorem evaluate_injective : Function.Injective (evaluate h Y t) := by
  intro a b
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact fun e => Quotient.sound ((related_iff a b).2 e)

private def restrictArrow {B : Scheme.{0}} [IsLocallyNoetherian B]
    (F : M g 1) (v : B ⟶ F.base) (s : B ⟶ S) (hs : v ≫ F.ground = s) :
    asTest s (cartesianStableFamily F.family v) ⟶ F where
  baseMap := v
  totalMap := (F.pullMap v).totalMap
  ground_eq := hs
  square := (F.pullMap v).square
  marks := (F.pullMap v).marks

variable {h Y t}

private abbrev D (h : 2 < 2 * g) (Y : M g 0) := forgetPointRepresentative h Y

private def toUniversal (h : 2 < 2 * g) (u : t ⟶ forgetPointCurve Y) :
    asTest (t.obj.hom ≫ Y.ground)
      (cartesianStableFamily (D h Y).left.family u.hom.left) ⟶ (D h Y).left :=
  restrictArrow (D h Y).left u.hom.left _ (by
    have hg : (D h Y).left.ground = Y.family.prestable.projection ≫ Y.ground :=
      (D h Y).hom.ground_eq.symm.trans (congrArg (· ≫ Y.ground)
        (forgetPointRepresentative_projection h Y))
    rw [hg, ← Category.assoc]
    exact congrArg (· ≫ Y.ground) (Over.w u.hom))

/-- Pulling back the universal marked family constructs a lift of every curve test. -/
def ofPoint (h : 2 < 2 * g) (u : t ⟶ forgetPointCurve Y) : ForgetPointLift h Y t where
  family := cartesianStableFamily (D h Y).left.family u.hom.left
  arrow := (Q h).map (toUniversal h u) ≫ (D h Y).hom
  base_eq := by
    change u.hom.left ≫ (D h Y).hom.baseMap = t.obj.hom
    rw [forgetPointRepresentative_projection]
    exact Over.w u.hom

theorem ofPoint_point (h : 2 < 2 * g) (u : t ⟶ forgetPointCurve Y) :
    (ofPoint h u).point = u := by
  let a : (ofPoint h u).marked ⟶ D h Y := CostructuredArrow.homMk (toUniversal h u) rfl
  apply ObjectProperty.hom_ext
  apply CostructuredArrow.hom_ext
  exact (forgetPointRepresentative_base h Y a).symm

/-- The universal marked object identifies the classes of actual lifts with the
points of the original curve, over every locally Noetherian test. -/
def evaluationEquiv (h : 2 < 2 * g) (Y : M g 0) (t : C Y) :
    Classes h Y t ≃ (t ⟶ forgetPointCurve Y) :=
  Equiv.ofBijective (evaluate h Y t)
    ⟨evaluate_injective h Y t, fun u => ⟨Quotient.mk _ (ofPoint h u),ofPoint_point h u⟩⟩

/-- Pullback is defined on actual marked families by their ordinary Cartesian pullbacks. -/
def restrict (f : t' ⟶ t) : ForgetPointLift h Y t' where
  family := cartesianStableFamily A.family f.hom.left
  arrow := (Q h).map (restrictArrow A.marked.left f.hom.left _ (by
    change f.hom.left ≫ t.obj.hom ≫ Y.ground = _
    rw [← Category.assoc, Over.w f.hom])) ≫ A.arrow
  base_eq := by
    change f.hom.left ≫ A.arrow.baseMap = _
    rw [A.base_eq, Over.w f.hom]

theorem restrict_point (f : t' ⟶ t) : (A.restrict f).point = f ≫ A.point := by
  let k := restrictArrow A.marked.left f.hom.left (t'.obj.hom ≫ Y.ground) (by
    change f.hom.left ≫ t.obj.hom ≫ Y.ground = _
    rw [← Category.assoc, Over.w f.hom])
  let a : (A.restrict f).marked ⟶ A.marked := CostructuredArrow.homMk k rfl
  apply ObjectProperty.hom_ext
  apply CostructuredArrow.hom_ext
  exact (retainedTest_naturality h Y a).symm

end ForgetPointLift

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves
