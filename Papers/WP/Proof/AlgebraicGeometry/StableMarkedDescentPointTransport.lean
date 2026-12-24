import Papers.WP.Proof.AlgebraicGeometry.StableMarkedPseudofunctorDescentProjections

/-! The actual action of a stable marked descent datum on scheme-valued
points of its family charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S V W : Scheme.{0}} {g n : ℕ} {ι : Type w} {B : ι → Scheme.{0}}
  {f : ∀ i, B i ⟶ S}
  (D : (stableMarkedFamilyPseudofunctor g n).DescentData f)

private abbrev F (i : ι) : StableMarkedCurveFamily (B i) g n := D.obj i

private abbrev p (i : ι) := (F D i).prestable.projection

/-- A point of the base-changed family obtained from a point of its
total scheme and the prescribed point of the base. -/
private def liftPoint {X T U : Scheme.{0}} (p₀ : X ⟶ T) (a : U ⟶ T)
    (x : U ⟶ X) (hx : x ≫ p₀ = a) : U ⟶ pullback p₀ a :=
  pullback.lift x (𝟙 U) (hx.trans (Category.id_comp _).symm)

private theorem liftPoint_fst {X T U : Scheme.{0}} (p₀ : X ⟶ T) (a : U ⟶ T)
    (x : U ⟶ X) (hx : x ≫ p₀ = a) :
    liftPoint p₀ a x hx ≫ pullback.fst p₀ a = x := pullback.lift_fst _ _ _

private theorem liftPoint_snd {X T U : Scheme.{0}} (p₀ : X ⟶ T) (a : U ⟶ T)
    (x : U ⟶ X) (hx : x ≫ p₀ = a) :
    liftPoint p₀ a x hx ≫ pullback.snd p₀ a = 𝟙 U := pullback.lift_snd _ _ _

private def chartTransport {i j : ι} (q : V ⟶ S) (a : V ⟶ B i) (b : V ⟶ B j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    cartesianStableFamily (F D i) a ⟶ cartesianStableFamily (F D j) b :=
  D.hom q a b ha hb

/-- Transport a point along the actual marked isomorphism from the
original descent datum. -/
def stableMarkedDescentPoint {i j : ι} (q : V ⟶ S) (a : V ⟶ B i) (b : V ⟶ B j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (x : V ⟶ (F D i).prestable.curve) (hx : x ≫ p D i = a) :
    V ⟶ (F D j).prestable.curve :=
  liftPoint (p D i) a x hx ≫ (chartTransport D q a b ha hb).iso.hom ≫
    pullback.fst (p D j) b

theorem stableMarkedDescentPoint_congr {i j : ι}
    {q q' : V ⟶ S} {a a' : V ⟶ B i} {b b' : V ⟶ B j}
    {ha : a ≫ f i = q} {ha' : a' ≫ f i = q'}
    {hb : b ≫ f j = q} {hb' : b' ≫ f j = q'}
    {x x' : V ⟶ (F D i).prestable.curve} {hx : x ≫ p D i = a} {hx' : x' ≫ p D i = a'}
    (eq_q : q = q') (eq_a : a = a') (eq_b : b = b') (eq_x : x = x') :
    stableMarkedDescentPoint D q a b ha hb x hx =
      stableMarkedDescentPoint D q' a' b' ha' hb' x' hx' := by
  cases eq_q
  cases eq_a
  cases eq_b
  cases eq_x
  rfl

@[reassoc]
theorem stableMarkedDescentPoint_over {i j : ι} (q : V ⟶ S)
    (a : V ⟶ B i) (b : V ⟶ B j) (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (x : V ⟶ (F D i).prestable.curve) (hx : x ≫ p D i = a) :
    stableMarkedDescentPoint D q a b ha hb x hx ≫ p D j = b := by
  let z := chartTransport D q a b ha hb
  have hz : z.iso.hom ≫ pullback.snd (p D j) b = pullback.snd (p D i) a := z.hom_over
  change (liftPoint (p D i) a x hx ≫ z.iso.hom ≫ pullback.fst (p D j) b) ≫ p D j = b
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc z.iso.hom, hz,
    ← Category.assoc, liftPoint, pullback.lift_snd, Category.id_comp]

private theorem liftPoint_transport {i j : ι} (q : V ⟶ S)
    (a : V ⟶ B i) (b : V ⟶ B j) (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (x : V ⟶ (F D i).prestable.curve) (hx : x ≫ p D i = a) :
    liftPoint (p D i) a x hx ≫ (chartTransport D q a b ha hb).iso.hom =
      liftPoint (p D j) b (stableMarkedDescentPoint D q a b ha hb x hx)
        (stableMarkedDescentPoint_over D q a b ha hb x hx) := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ pullback.fst (p D j) b =
      liftPoint (p D j) b (stableMarkedDescentPoint D q a b ha hb x hx) _ ≫
        pullback.fst (p D j) b
    rw [liftPoint_fst]
    exact Category.assoc _ _ _
  · let z := chartTransport D q a b ha hb
    have hz : z.iso.hom ≫ pullback.snd (p D j) b = pullback.snd (p D i) a := z.hom_over
    change (liftPoint (p D i) a x hx ≫ z.iso.hom) ≫ pullback.snd (p D j) b =
      liftPoint (p D j) b _ _ ≫ pullback.snd (p D j) b
    rw [Category.assoc, hz, liftPoint_snd, liftPoint_snd]

@[simp]
theorem stableMarkedDescentPoint_self {i : ι} (q : V ⟶ S) (a : V ⟶ B i)
    (ha : a ≫ f i = q) (x : V ⟶ (F D i).prestable.curve) (hx : x ≫ p D i = a) :
    stableMarkedDescentPoint D q a a ha ha x hx = x := by
  have hz : chartTransport D q a a ha ha = 𝟙 (cartesianStableFamily (F D i) a) :=
    D.hom_self q a ha
  unfold stableMarkedDescentPoint
  rw [hz]
  change liftPoint (p D i) a x hx ≫ 𝟙 _ ≫ pullback.fst (p D i) a = x
  rw [Category.id_comp, liftPoint, pullback.lift_fst]

theorem stableMarkedDescentPoint_trans {i j k : ι} (q : V ⟶ S)
    (a : V ⟶ B i) (b : V ⟶ B j) (c : V ⟶ B k)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (hc : c ≫ f k = q)
    (x : V ⟶ (F D i).prestable.curve) (hx : x ≫ p D i = a) :
    stableMarkedDescentPoint D q b c hb hc (stableMarkedDescentPoint D q a b ha hb x hx)
      (stableMarkedDescentPoint_over D q a b ha hb x hx) =
        stableMarkedDescentPoint D q a c ha hc x hx := by
  have hz : (chartTransport D q a b ha hb).iso.hom ≫
      (chartTransport D q b c hb hc).iso.hom = (chartTransport D q a c ha hc).iso.hom :=
    congrArg (fun T : cartesianStableFamily (F D i) a ⟶
      cartesianStableFamily (F D k) c => T.iso.hom) (D.hom_comp q a b c ha hb hc)
  change liftPoint (p D j) b (stableMarkedDescentPoint D q a b ha hb x hx) _ ≫
    (chartTransport D q b c hb hc).iso.hom ≫ pullback.fst (p D k) c =
      liftPoint (p D i) a x hx ≫ (chartTransport D q a c ha hc).iso.hom ≫ pullback.fst (p D k) c
  rw [← liftPoint_transport D, Category.assoc, ← Category.assoc
    (chartTransport D q a b ha hb).iso.hom, hz]

private theorem chartTransport_precomp_project {i j : ι} (q : V ⟶ S)
    (a : V ⟶ B i) (b : V ⟶ B j) (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (u : W ⟶ V) :
    (chartTransport D (u ≫ q) (u ≫ a) (u ≫ b)
        (by simp only [Category.assoc, ha]) (by simp only [Category.assoc, hb])).iso.hom ≫
      pullback.fst (p D j) (u ≫ b) =
    markedCartesianRestriction (p D i) a u (u ≫ a) rfl ≫
      (chartTransport D q a b ha hb).iso.hom ≫ pullback.fst (p D j) b := by
  let z := chartTransport D q a b ha hb
  let z' := chartTransport D (u ≫ q) (u ≫ a) (u ≫ b)
      (by simp only [Category.assoc, ha]) (by simp only [Category.assoc, hb])
  let z₀ : cartesianStableFamily (F D i) (u ≫ a) ⟶ cartesianStableFamily (F D j) (u ≫ b) :=
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (F := stableMarkedFamilyPseudofunctor g n) (M₁ := F D i) (M₂ := F D j)
      (f₁ := a) (f₂ := b) z u (u ≫ a) (u ≫ b) rfl rfl
  have h : z₀ = z' := D.pullHom_hom u q (u ≫ q) rfl a b ha hb (u ≫ a) (u ≫ b) rfl rfl
  have hz₀ : z₀.iso.hom ≫ pullback.fst (p D j) (u ≫ b) =
      markedCartesianRestriction (p D i) a u (u ≫ a) rfl ≫
        z.iso.hom ≫ pullback.fst (p D j) b :=
    stableMarkedPullHomRestriction_fst (F D i) (F D j) a b z u (u ≫ a) (u ≫ b) rfl rfl
  exact (congrArg (fun k => k.iso.hom ≫ pullback.fst (p D j) (u ≫ b)) h).symm.trans hz₀

theorem stableMarkedDescentPoint_precomp {i j : ι} (q : V ⟶ S)
    (a : V ⟶ B i) (b : V ⟶ B j) (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (x : V ⟶ (F D i).prestable.curve) (hx : x ≫ p D i = a) (u : W ⟶ V) :
    stableMarkedDescentPoint D (u ≫ q) (u ≫ a) (u ≫ b)
      (by simp only [Category.assoc, ha]) (by simp only [Category.assoc, hb])
      (u ≫ x) (by simp only [Category.assoc, hx]) =
      u ≫ stableMarkedDescentPoint D q a b ha hb x hx := by
  let z := chartTransport D q a b ha hb
  let z' := chartTransport D (u ≫ q) (u ≫ a) (u ≫ b)
      (by simp only [Category.assoc, ha]) (by simp only [Category.assoc, hb])
  have hz : z'.iso.hom ≫ pullback.fst (p D j) (u ≫ b) = _ :=
    chartTransport_precomp_project D q a b ha hb u
  have hpoint :
      liftPoint (p D i) (u ≫ a) (u ≫ x) (by simp only [Category.assoc, hx]) ≫
        markedCartesianRestriction (p D i) a u (u ≫ a) rfl =
      u ≫ liftPoint (p D i) a x hx := by
    apply pullback.hom_ext
    · simp only [Category.assoc, markedCartesianRestriction_fst, liftPoint_fst]
    · rw [Category.assoc, markedCartesianRestriction, pullback.lift_snd, ← Category.assoc,
        liftPoint_snd, Category.id_comp, Category.assoc u, liftPoint_snd, Category.comp_id]
  change liftPoint (p D i) (u ≫ a) (u ≫ x) _ ≫ z'.iso.hom ≫
    pullback.fst (p D j) (u ≫ b) =
      u ≫ liftPoint (p D i) a x hx ≫ z.iso.hom ≫ pullback.fst (p D j) b
  rw [hz, ← Category.assoc _ (markedCartesianRestriction _ _ _ _ _), hpoint, Category.assoc]

/-- On the actual pullback scheme, the universal source point evaluates
to the first projection of the supplied descent isomorphism. -/
theorem stableMarkedDescentPoint_onPullback {i j : ι} (q : V ⟶ S)
    (a : V ⟶ B i) (b : V ⟶ B j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    let u := pullback.snd (p D i) a
    let z : cartesianStableFamily (F D i) a ⟶ cartesianStableFamily (F D j) b :=
      D.hom q a b ha hb
    stableMarkedDescentPoint D (u ≫ q) (u ≫ a) (u ≫ b)
      (by simp only [Category.assoc, ha]) (by simp only [Category.assoc, hb])
      (pullback.fst (p D i) a) pullback.condition =
        z.iso.hom ≫ pullback.fst (p D j) b := by
  let u := pullback.snd (p D i) a
  let x := pullback.fst (p D i) a
  let z := chartTransport D q a b ha hb
  let z' := chartTransport D (u ≫ q) (u ≫ a) (u ≫ b)
    (by simp only [Category.assoc, ha]) (by simp only [Category.assoc, hb])
  have hz : z'.iso.hom ≫ pullback.fst (p D j) (u ≫ b) = _ :=
    chartTransport_precomp_project D q a b ha hb u
  have hpoint :
      liftPoint (p D i) (u ≫ a) x pullback.condition ≫
        markedCartesianRestriction (p D i) a u (u ≫ a) rfl = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, markedCartesianRestriction_fst, liftPoint_fst, Category.id_comp, x]
    · rw [Category.assoc, markedCartesianRestriction, pullback.lift_snd,
        ← Category.assoc, liftPoint_snd, Category.id_comp]
  change liftPoint (p D i) (u ≫ a) x pullback.condition ≫ z'.iso.hom ≫
    pullback.fst (p D j) (u ≫ b) = z.iso.hom ≫ pullback.fst (p D j) b
  rw [hz, ← Category.assoc _ (markedCartesianRestriction _ _ _ _ _), hpoint, Category.id_comp]

/-- Every transport preserves the chosen ordered sections as scheme
morphisms over the actual overlap. -/
theorem stableMarkedDescentPoint_mark {i j : ι} (q : V ⟶ S)
    (a : V ⟶ B i) (b : V ⟶ B j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) (k : Fin n) :
    stableMarkedDescentPoint D q a b ha hb (a ≫ (F D i).prestable.marks k)
      (by rw [Category.assoc, (F D i).prestable.section_eq, Category.comp_id]) =
      b ≫ (F D j).prestable.marks k := by
  let z := chartTransport D q a b ha hb
  let Fi := F D i
  let Fj := F D j
  have hmark : (a ≫ Fi.prestable.marks k) ≫ p D i = a := by
    rw [Category.assoc, Fi.prestable.section_eq, Category.comp_id]
  have hi : liftPoint (p D i) a (a ≫ Fi.prestable.marks k) hmark =
      cartesianMarks (p D i) a Fi.prestable.marks Fi.prestable.section_eq k := by
    apply pullback.hom_ext
    · rw [liftPoint_fst, cartesianMarks_fst]
    · rw [liftPoint_snd, cartesianMarks_snd]
  have hz : cartesianMarks (p D i) a Fi.prestable.marks Fi.prestable.section_eq k ≫ z.iso.hom =
      cartesianMarks (p D j) b Fj.prestable.marks Fj.prestable.section_eq k := z.marks k
  change liftPoint (p D i) a (a ≫ Fi.prestable.marks k) _ ≫ z.iso.hom ≫
    pullback.fst (p D j) b = b ≫ Fj.prestable.marks k
  rw [hi, ← Category.assoc, hz, cartesianMarks_fst]

end WP.AlgebraicGeometry.MarkedCurves
