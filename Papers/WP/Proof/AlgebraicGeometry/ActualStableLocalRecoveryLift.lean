import Papers.WP.Proof.AlgebraicGeometry.ActualStableCoverLiftAmalgamation
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedZariskiStack
import Mathlib.CategoryTheory.Sites.Descent.Precoverage

/-! The glued comparisons form an actual descent cocycle and extend the original arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe w

namespace WP.AlgebraicGeometry.MarkedCurves.ActualStableCoverLift

private abbrev M (g n : ℕ) := stableMarkedFamilyPseudofunctor g n

private theorem transport_identity {C D : Type*} [Category C] [Category D]
    (P : C ⥤ D) (X : C) {Y Z : D} (e : P.obj X ≅ Y) (a : Y ⟶ Z) [IsIso a] :
    e.inv ≫ P.map (𝟙 X) ≫ e.hom = a ≫ inv a := by
  have h : P.map (𝟙 X) = 𝟙 (P.obj X) := CategoryTheory.Functor.map_id P X
  rw [h, Category.id_comp, Iso.inv_hom_id, IsIso.hom_inv_id]

variable {g n : ℕ} {S T T' T'' U V : Scheme.{0}} {ι : Type w} {X : ι → Scheme.{0}}
  {f : ∀ i, X i ⟶ S} (hf : Sieve.ofArrows X f ∈ Scheme.fppfTopology S)
  {D : (M g n).DescentData f} {p : T ⟶ S} {p' : T' ⟶ S} {p'' : T'' ⟶ S}
  {F : StableMarkedCurveFamily T g n} {G : StableMarkedCurveFamily T' g n}
  {H : StableMarkedCurveFamily T'' g n}
  (A : ActualStableCoverLift D p F) (B : ActualStableCoverLift D p' G)
  (C : ActualStableCoverLift D p'' H)
  (q : U ⟶ S) (x : U ⟶ T) (y : U ⟶ T') (z : U ⟶ T'')
  (hx : x ≫ p = q) (hy : y ≫ p' = q) (hz : z ≫ p'' = q)

/-- The unique glued arrow of the two actual local models. -/
def glued : cartesianStableFamily F x ⟶ cartesianStableFamily G y :=
  (existsUnique_transition hf q A B x y hx hy).choose

/-- Characterization of the glued arrow along every refinement through a given member. -/
theorem glued_at (k : V ⟶ U) (q' : V ⟶ S) (hk : k ≫ q = q')
    (x' : V ⟶ T) (y' : V ⟶ T') {i : ι} (a : V ⟶ X i)
    (h₁ : k ≫ x = x') (h₂ : k ≫ y = y') (hx' : x' ≫ p = q') (hy' : y' ≫ p' = q')
    (ha : a ≫ f i = q') :
    pullHom (F := M g n) (M₁ := F) (M₂ := G) (f₁ := x) (f₂ := y)
        (glued hf A B q x y hx hy) k x' y' h₁ h₂ =
      A.transition B q' x' y' a hx' hy' ha := by
  subst x' y' q'
  exact (existsUnique_transition hf q A B x y hx hy).choose_spec.1 ⟨V, i, k, a, ha⟩

/-- The true restrictions of the glued arrows are their glued restrictions. -/
theorem glued_pull (k : V ⟶ U) (q' : V ⟶ S) (hk : k ≫ q = q')
    (x' : V ⟶ T) (y' : V ⟶ T') (h₁ : k ≫ x = x') (h₂ : k ≫ y = y')
    (hx' : x' ≫ p = q') (hy' : y' ≫ p' = q') :
    pullHom (F := M g n) (M₁ := F) (M₂ := G) (f₁ := x) (f₂ := y)
        (glued hf A B q x y hx hy) k x' y' h₁ h₂ = glued hf A B q' x' y' hx' hy' := by
  apply (existsUnique_transition hf q' A B x' y' hx' hy').choose_spec.2
  intro i
  rw [pullHom_pullHom]
  exact glued_at hf A B q x y hx hy (i.base ≫ k) (i.base ≫ q')
    (by rw [Category.assoc, hk]) (i.base ≫ x') (i.base ≫ y') i.point
    (by rw [Category.assoc, h₁]) (by rw [Category.assoc, h₂])
    (by rw [Category.assoc, hx']) (by rw [Category.assoc, hy']) i.comm

/-- The self-comparison is the identity on the actual marked family. -/
theorem glued_self : glued hf A A q x x hx hx = 𝟙 _ := by
  symm
  apply (existsUnique_transition hf q A A x x hx hx).choose_spec.2
  intro i
  rw [actualStablePullHom_composite]
  let c := cartesianStableFamilyComposition (g := g) (n := n) x i.base
  let P := cartesianStableFamilyFunctor (g := g) (n := n) i.base
  let G := cartesianStableFamily F x
  let e : P.obj G ≅ cartesianStableFamily F (i.base ≫ x) := c.app F
  let a := A.hom (i.base ≫ q) (i.base ≫ x) i.point (by rw [Category.assoc, hx]) i.comm
  change e.inv ≫ P.map (𝟙 G) ≫ e.hom = a ≫ inv a
  exact transport_identity P G e a

/-- The actual glued comparisons satisfy the full triple equation. -/
theorem glued_comp :
    glued hf A B q x y hx hy ≫ glued hf B C q y z hy hz =
      glued hf A C q x z hx hz := by
  apply (existsUnique_transition hf q A C x z hx hz).choose_spec.2
  intro i
  let k := i.base
  let a := glued hf A B q x y hx hy
  let b := glued hf B C q y z hy hz
  have ha := (existsUnique_transition hf q A B x y hx hy).choose_spec.1 i
  have hb := (existsUnique_transition hf q B C y z hy hz).choose_spec.1 i
  change pullHom (F := M g n) (M₁ := F) (M₂ := H) (f₁ := x) (f₂ := z)
      (a ≫ b) k (k ≫ x) (k ≫ z) rfl rfl = _
  rw [actualStablePullHom_composite, Functor.map_comp]
  rw [actualStablePullHom_composite] at ha hb
  have h := congrArg₂ (· ≫ ·) ha hb
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc] at h
  refine h.trans ?_
  simp only [onMember, transition, Category.assoc, IsIso.inv_hom_id_assoc]

/-- On two originally given charts the glued arrow is the originally supplied descent arrow. -/
theorem glued_original (D : (M g n).DescentData f) {i j : ι}
    (a : U ⟶ X i) (b : U ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    glued hf (original D i) (original D j) q a b ha hb = D.hom q a b ha hb := by
  symm
  apply (existsUnique_transition hf q (original D i) (original D j) a b ha hb).choose_spec.2
  intro k
  let t := k.base ≫ q
  have h₁ : (k.base ≫ a) ≫ f i = t := by rw [Category.assoc, ha]
  have h₂ : (k.base ≫ b) ≫ f j = t := by rw [Category.assoc, hb]
  refine (D.pullHom_hom k.base q t rfl a b ha hb (k.base ≫ a) (k.base ≫ b) rfl rfl).trans ?_
  apply (cancel_mono (D.hom t (k.base ≫ b) k.point h₂ k.comm)).mp
  exact (D.hom_comp t (k.base ≫ a) (k.base ≫ b) k.point h₁ h₂ k.comm).trans
    ((original D i).transition_comp (original D j) t _ _ _ h₁ h₂ k.comm).symm

end WP.AlgebraicGeometry.MarkedCurves.ActualStableCoverLift

end

/-! Effective descent is Zariski local on the base of the original stable-family datum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite

universe w w'

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualStableCoverLift

variable {g n : ℕ} {S : Scheme.{0}} {ι : Type w} {X : ι → Scheme.{0}}
  {f : ∀ i, X i ⟶ S} (hf : Sieve.ofArrows X f ∈ Scheme.fppfTopology S)
  {κ : Type w'} {Y : κ → Scheme.{0}} (q : ∀ i, Y i ⟶ S)

private abbrev M (g n : ℕ) := stableMarkedFamilyPseudofunctor g n

private abbrev charts (X : ι → Scheme.{0}) (Y : κ → Scheme.{0}) := Sum.elim X Y

private def arrows (f : ∀ i, X i ⟶ S) (q : ∀ i, Y i ⟶ S) :
    ∀ i, charts X Y i ⟶ S
  | .inl i => f i
  | .inr i => q i

variable (D : (M g n).DescentData f) (H : ∀ i, StableMarkedCurveFamily (Y i) g n)
  (A : ∀ i, ActualStableCoverLift D (q i) (H i))

private def families : ∀ i, StableMarkedCurveFamily (charts X Y i) g n
  | .inl i => D.obj i
  | .inr i => H i

private def lifts : ∀ i, ActualStableCoverLift D (arrows f q i) (families D H i)
  | .inl i => original D i
  | .inr i => A i

/-- Gluing the actual mixed arrows extends the given datum to the union of the old and
new charts, with the prescribed old charts among its members. -/
def actualStableMarkedAugmentedDatum : (M g n).DescentData (arrows f q) where
  obj i := families D H i
  hom V t i j x y hx hy := glued hf (lifts q D H A i) (lifts q D H A j) t x y hx hy
  pullHom_hom V U k t t' ht i j x y hx hy x' y' h₁ h₂ :=
    glued_pull hf (lifts q D H A i) (lifts q D H A j) t x y hx hy k t' ht x' y' h₁ h₂
      (by rw [← h₁, Category.assoc, hx, ht]) (by rw [← h₂, Category.assoc, hy, ht])
  hom_self V t i x hx := glued_self hf (lifts q D H A i) t x hx
  hom_comp V t i j k x y z hx hy hz :=
    glued_comp hf (lifts q D H A i) (lifts q D H A j) (lifts q D H A k) t x y z hx hy hz

/-- Restriction to each original overlap reads the exact originally supplied descent map. -/
theorem actualStableMarkedAugmentedDatum_original {V : Scheme.{0}} (t : V ⟶ S)
    {i j : ι} (x : V ⟶ X i) (y : V ⟶ X j) (hx : x ≫ f i = t) (hy : y ≫ f j = t) :
    (actualStableMarkedAugmentedDatum hf q D H A).hom t
        (i₁ := .inl i) (i₂ := .inl j) x y hx hy = D.hom t x y hx hy :=
  glued_original hf t D x y hx hy

include hf A in
/-- Given actual local lifts on a Zariski covering family, the original fppf datum is
effective. The global isomorphism is taken in the original category of descent data. -/
theorem exists_actualStableMarkedRecovery_of_zariskiLocalLifts
    (hq : Sieve.ofArrows Y q ∈ Scheme.zariskiTopology S) :
    ∃ G : StableMarkedCurveFamily S g n, Nonempty (((M g n).toDescentData f).obj G ≅ D) := by
  let : (M g n).IsStack Scheme.zariskiTopology := stableMarkedFamily_isStack_zariski g n
  let u : ∀ i : ι ⊕ κ, charts X Y i ⟶ S := arrows f q
  have hu : Sieve.ofArrows (charts X Y) u ∈ Scheme.zariskiTopology S := by
    apply Scheme.zariskiTopology.superset_covering _ hq
    rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    intro i
    exact Sieve.ofArrows_mk (X := S) (charts X Y) u (.inr i)
  let : ((M g n).toDescentData u).IsEquivalence := (M g n).isEquivalence_toDescentData u hu
  let D' := actualStableMarkedAugmentedDatum hf q D H A
  let G := ((M g n).toDescentData u).objPreimage D'
  let E := ((M g n).toDescentData u).objObjPreimageIso D'
  let e (i : ι) : cartesianStableFamily G (f i) ≅
      (show StableMarkedCurveFamily (X i) g n from D.obj i) :=
    (Groupoid.isoEquivHom _ _).symm (E.hom.hom (.inl i))
  refine ⟨G, ⟨Pseudofunctor.DescentData.isoMk e ?_⟩⟩
  intro V t i j x y hx hy
  have he := E.hom.comm t (i₁ := .inl i) (i₂ := .inl j) x y hx hy
  rw [← actualStableMarkedAugmentedDatum_original hf q D H A t x y hx hy]
  exact he

end WP.AlgebraicGeometry.MarkedCurves

end

/-! Local object recovery extends from a single fppf member to every original factorization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor.DescentData

universe w
universe v a b

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ} {S U : Scheme.{0}} {ι : Type w} {X : ι → Scheme.{0}}
  {f : ∀ i, X i ⟶ S} (p : U ⟶ S)

private abbrev I := ActualStableLiftIndex f p

/-- Restriction of the original descent datum to all factorizations over the test scheme. -/
def actualStableDatumAllLifts (D : (M g n).DescentData f) :
    (M g n).DescentData (fun i : I (f := f) p => i.base) :=
  pullFunctorObj (p := p) (α := fun i => i.member) (p' := fun i => i.point)
    (fun i => i.comm) D

/-- Restrict the same original datum to one member, without changing the given family
or passing to the pullback by an identity to define that family. -/
def actualStableDatumOneLift (D : (M g n).DescentData f) (i : I (f := f) p) :
    (M g n).DescentData (fun _ : Unit => i.base) :=
  pullFunctorObj (p := p) (α := fun _ => i.member) (p' := fun _ => i.point)
    (fun _ => i.comm) D

-- Keep the prestack arbitrary while comparing the two restrictions on the one-member cover.
-- The open and marked-family instances are supplied only after this comparison.
private def liftOneMember (P : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{a, b})
    [P.IsPrestack Scheme.fppfTopology] {κ : Type v} {Y : κ → Scheme.{0}}
    (s : ∀ j, Y j ⟶ U) (α : κ → ι) (z : ∀ j, Y j ⟶ X (α j))
    (w : ∀ j, z j ≫ f (α j) = s j ≫ p) (D : P.DescentData f)
    (i : κ) (ht : Sieve.ofArrows (fun _ : Unit => Y i) (fun _ => s i) ∈
      Scheme.fppfTopology U) (H : P.obj (.mk (op U)))
    (e : (P.toDescentData (fun _ : Unit => s i)).obj H ≅
      pullFunctorObj (p := p) (f' := fun _ : Unit => s i) (α := fun _ => α i) (p' := fun _ => z i)
        (fun _ => w i) D) :
    (P.toDescentData s).obj H ≅ pullFunctorObj (p := p) (f' := s) (α := α) (p' := z) w D := by
  let t := fun _ : Unit => s i
  let a : Unit → κ := fun _ => i
  let b : ∀ j, Y i ⟶ Y (a j) := fun _ => 𝟙 _
  have hb : ∀ j, b j ≫ s (a j) = t j := fun _ => Category.id_comp _
  let L := fullyFaithfulPullFunctor P (α := a) (p' := b) hb ht
  let K := pullFunctor P (f := t) (p := 𝟙 U) (f' := t) (α := id)
    (p' := fun _ => 𝟙 (Y i)) (fun _ => (Category.id_comp _).trans (Category.comp_id _).symm)
  exact L.preimageIso (K.mapIso e)

/-- Full faithfulness on a covering member lifts its actual recovery isomorphism to all
the original simultaneous factorizations over this local base. -/
def actualStableDatumAllLifts_of_oneFppf (D : (M g n).DescentData f)
    (i : I (f := f) p) [Flat i.base] [Surjective i.base] [LocallyOfFinitePresentation i.base]
    (H : StableMarkedCurveFamily U g n)
    (e : ((M g n).toDescentData (fun _ : Unit => i.base)).obj H ≅ actualStableDatumOneLift p D i) :
    ((M g n).toDescentData (fun k : I (f := f) p => k.base)).obj H ≅
      actualStableDatumAllLifts p D := by
  let : (M g n).IsPrestack Scheme.fppfTopology := stableMarkedFamily_isPrestack_fppf g n
  let t := fun _ : Unit => i.base
  have ht : Sieve.ofArrows (fun _ : Unit => i.Y) t ∈ Scheme.fppfTopology U := by
    rw [Sieve.ofArrows, Presieve.ofArrows_of_unique]
    exact Precoverage.generate_mem_toGrothendieck i.base.singleton_mem_fppfPrecoverage
  exact liftOneMember p (M g n) (Y := fun k : I (f := f) p => k.Y)
    (fun k => k.base) (fun k => k.member) (fun k => k.point) (fun k => k.comm)
    D i ht H e

end WP.AlgebraicGeometry.MarkedCurves

end

/-! A recovery over the factorization family supplies every original mixed marked arrow. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem readRecoverySquare {C : Type*} [Category C] {A B B' D D' E E' : C}
    (i : A ≅ B) (j : A ≅ B') (x : D ≅ E) (y : D' ≅ E')
    (a : B ⟶ E) (b : B' ⟶ E') (t : D ⟶ D')
    (h : a ≫ x.inv ≫ t ≫ y.hom = (i.inv ≫ j.hom) ≫ b) :
    (i.hom ≫ a ≫ x.inv) ≫ t = j.hom ≫ b ≫ y.inv := by
  have hh := congrArg (fun z => i.hom ≫ z ≫ y.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using hh

variable {g n : ℕ} {S U V W : Scheme.{0}} {ι : Type w} {X : ι → Scheme.{0}}
  {f : ∀ i, X i ⟶ S} (p : U ⟶ S)

private def triangle {X Y Z : Scheme.{0}} (H : StableMarkedCurveFamily X g n)
    (a : Y ⟶ X) (b : Z ⟶ Y) (t : Z ⟶ X) (h : b ≫ a = t) :
    cartesianStableFamily H t ≅ cartesianStableFamily (cartesianStableFamily H a) b :=
  (Cat.Hom.toNatIso ((M g n).mapComp' a.op.toLoc b.op.toLoc t.op.toLoc
    (by subst t; rfl))).app H

variable (D : (M g n).DescentData f) (H : StableMarkedCurveFamily U g n)
  (e : ((M g n).toDescentData (fun k : I (f := f) p => k.base)).obj H ≅
    actualStableDatumAllLifts p D)

private abbrev old (i : ι) : StableMarkedCurveFamily (X i) g n := D.obj i

private abbrev part (q : V ⟶ S) (x : V ⟶ U) {i : ι} (a : V ⟶ X i)
    (hx : x ≫ p = q) (ha : a ≫ f i = q) : I (f := f) p :=
  ⟨V, i, x, a, ha.trans hx.symm⟩

private abbrev comparison (q : V ⟶ S) (x : V ⟶ U) {i : ι} (a : V ⟶ X i)
    (hx : x ≫ p = q) (ha : a ≫ f i = q) :
    cartesianStableFamily H x ⟶ cartesianStableFamily (old D i) a :=
  e.hom.hom (part p q x a hx ha)

set_option maxHeartbeats 1400000 in
-- The descent square compares the original test arrow with the identity on the refined test.
/-- A single square of the actual recovery gives both refinement compatibility and the
original transition equation. -/
private theorem comparison_square (k : W ⟶ V) (q : V ⟶ S) (q' : W ⟶ S)
    (x : V ⟶ U) {i j : ι} (a : V ⟶ X i) (hx : x ≫ p = q) (ha : a ≫ f i = q)
    (x' : W ⟶ U) (a' : W ⟶ X i) (b : W ⟶ X j)
    (hkx : k ≫ x = x') (hka : k ≫ a = a')
    (hx' : x' ≫ p = q') (ha' : a' ≫ f i = q') (hb : b ≫ f j = q') :
    pullHom (F := M g n) (M₁ := H) (M₂ := old D i) (f₁ := x) (f₂ := a)
        (comparison p D H e q x a hx ha) k x' a' hkx hka ≫
          D.hom q' a' b ha' hb =
      comparison p D H e q' x' b hx' hb := by
  let A := part p q x a hx ha
  let B := part p q' x' b hx' hb
  let F := M g n
  let m := comparison p D H e q x a hx ha
  let n' := comparison p D H e q' x' b hx' hb
  let i₀ := triangle H x k x' hkx
  let j₀ := triangle H x' (𝟙 W) x' (Category.id_comp _)
  let i₁ := triangle (old D i) a k a' hka
  let j₁ := triangle (old D j) b (𝟙 W) b (Category.id_comp _)
  let d : cartesianStableFamily (old D i) a' ⟶ cartesianStableFamily (old D j) b :=
    D.hom q' a' b ha' hb
  have h := e.hom.comm x' (i₁ := A) (i₂ := B) k (𝟙 W) hkx (Category.id_comp _)
  have hBase : k ≫ A.base = x' := hkx
  have hRight : (𝟙 W) ≫ B.base = k ≫ A.base := (Category.id_comp x').trans hBase.symm
  have hGround : (k ≫ A.base) ≫ p = q' := (congrArg (· ≫ p) hBase).trans hx'
  have hD := Pseudofunctor.DescentData.pullFunctorObjHom_eq (p := p)
    (f' := fun z : I (f := f) p => z.base) (α := fun z => z.member)
    (p' := fun z => z.point) (fun z => z.comm) D (k ≫ A.base) (j₁ := A) (j₂ := B)
    k (𝟙 W) q' a' b rfl hRight hGround hka (Category.id_comp _)
  dsimp only [actualStableDatumAllLifts, Pseudofunctor.DescentData.pullFunctorObj] at h
  rw [hD] at h
  have hw : (cartesianStableFamilyFunctor k).map m ≫ i₁.inv ≫ d ≫ j₁.hom =
      (i₀.inv ≫ j₀.hom) ≫ (cartesianStableFamilyFunctor (𝟙 W)).map n' := h
  refine (readRecoverySquare i₀ j₀ i₁ j₁ _ _ d hw).trans ?_
  exact pullHom_id (F := F) (M₁ := H) (M₂ := old D j) (f₁ := x') (f₂ := b) n'

/-- The local recovery extends to an actual lift over every old member. -/
def actualStableCoverLiftOfRecovery : ActualStableCoverLift D p H where
  hom := by
    intro V q x i a hx ha
    exact comparison p D H e q x a hx ha
  pull := by
    intro V W k q q' _ x i a hx ha x' a' hkx hka hx' ha'
    have h := comparison_square p D H e k q q' x a hx ha x' a' a' hkx hka hx' ha' ha'
    rw [D.hom_self q' a' ha', Category.comp_id] at h
    exact h
  comp := by
    intro W q x i j a b hx ha hb
    have h := comparison_square p D H e (𝟙 _) q q x a hx ha x a b (Category.id_comp _)
      (Category.id_comp _) hx ha hb
    rw [pullHom_id] at h
    exact h

/-- One fppf member carrying the actual descent isomorphism suffices to lift an object
over its whole base neighbourhood. -/
def actualStableCoverLiftOfOneFppf
    (i : I (f := f) p) [Flat i.base] [Surjective i.base] [LocallyOfFinitePresentation i.base]
    (d : ((M g n).toDescentData (fun _ : Unit => i.base)).obj H ≅
      actualStableDatumOneLift p D i) : ActualStableCoverLift D p H :=
  actualStableCoverLiftOfRecovery p D H (actualStableDatumAllLifts_of_oneFppf p D i H d)

end WP.AlgebraicGeometry.MarkedCurves

end
