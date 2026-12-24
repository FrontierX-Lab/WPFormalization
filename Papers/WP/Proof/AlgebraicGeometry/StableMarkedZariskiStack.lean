import Papers.WP.Proof.AlgebraicGeometry.StableMarkedZariskiDescentCocycle
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFppfPrestack

/-! Actual Zariski object descent for the original stable marked family
pseudofunctor, with literal recovery of the supplied marked transitions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S Y : Scheme.{0}} {g n : ℕ} (C : S.OpenCover)
  (D : (stableMarkedFamilyPseudofunctor g n).DescentData C.f)

private abbrev F (i : C.I₀) := zariskiDescentFamily C D i
private abbrev p (i : C.I₀) := (F C D i).prestable.projection

/-- Glue the original total stable curves and ordered sections of the
given Zariski descent datum on their actual Cartesian overlaps. -/
def zariskiDescentStableMarkedFamily : StableMarkedCurveFamily S g n :=
  cartesianEffectiveDescentFamily C (F C D) (zariskiDescentTransitions C D)
    (zariskiDescentTransitions_cocycle C D) (zariskiDescentTransitions_marks C D)

private abbrev q := (zariskiDescentStableMarkedFamily C D).prestable.projection

/-- Recover the original local marked family by the actual pullback
along its given Zariski chart of the base. -/
def zariskiDescentStableMarkedFamilyIso (i : C.I₀) :
    F C D i ≅ cartesianStableFamily (zariskiDescentStableMarkedFamily C D) (C.f i) :=
  cartesianEffectiveDescentFamily_iso C (F C D) (zariskiDescentTransitions C D)
    (zariskiDescentTransitions_cocycle C D) (zariskiDescentTransitions_marks C D) i

private theorem transition_on_base_pullback {i j : C.I₀} (a : Y ⟶ C.X i)
    (b : Y ⟶ C.X j) (t : Y ⟶ S) (ha : a ≫ C.f i = t) (hb : b ≫ C.f j = t) :
    let x := pullback.fst (p C D i) a
    let u := pullback.snd (p C D i) a
    let w : pullback (p C D i) a ⟶ chartOverlap C (p C D) i j :=
      pullback.lift x (u ≫ b) (by
        rw [← Category.assoc x, pullback.condition, Category.assoc u a, Category.assoc u b, ha, hb])
    let d : cartesianStableFamily (F C D i) a ⟶ cartesianStableFamily (F C D j) b :=
      D.hom t a b ha hb
    w ≫ (zariskiDescentTransitions C D).map i j ≫ chartOverlapFst C (p C D) j i =
      d.iso.hom ≫ pullback.fst (p C D j) b := by
  intro x u w d
  let ai := chartOverlapFst C (p C D) i j ≫ p C D i
  let bj := chartOverlapSnd C (p C D) i j
  have hwx : w ≫ chartOverlapFst C (p C D) i j = x := pullback.lift_fst _ _ _
  have hwa : w ≫ ai = u ≫ a := by
    rw [← Category.assoc, hwx]
    exact pullback.condition
  have hwb : w ≫ bj = u ≫ b := pullback.lift_snd _ _ _
  have hwq : w ≫ ai ≫ C.f i = u ≫ t := by
    rw [← Category.assoc, hwa, Category.assoc, ha]
  rw [zariskiDescentTransitions_fst_on]
  exact (stableMarkedDescentPoint_congr D
    (ha' := by simp only [Category.assoc, ha, u])
    (hb' := by simp only [Category.assoc, hb, u]) (hx' := pullback.condition)
    hwq hwa hwb hwx).trans (stableMarkedDescentPoint_onPullback D t a b ha hb)

set_option maxHeartbeats 1000000 in
private theorem zariski_recovery_compatibility {i j : C.I₀} (t : Y ⟶ S)
    (a : Y ⟶ C.X i) (b : Y ⟶ C.X j) (ha : a ≫ C.f i = t) (hb : b ≫ C.f j = t) :
    let G := zariskiDescentStableMarkedFamily C D
    let E := stableMarkedFamilyPseudofunctor g n
    (E.map a.op.toLoc).toFunctor.map (zariskiDescentStableMarkedFamilyIso C D i).hom ≫
      (Pseudofunctor.DescentData.ofObj (F := E) (f := C.f) G).hom t a b ha hb =
    D.hom t a b ha hb ≫
      (E.map b.op.toLoc).toFunctor.map (zariskiDescentStableMarkedFamilyIso C D j).hom := by
  let G := zariskiDescentStableMarkedFamily C D
  let pG := q C D
  let ei := (zariskiDescentStableMarkedFamilyIso C D i).hom
  let ej := (zariskiDescentStableMarkedFamilyIso C D j).hom
  let ei' := (cartesianStableFamilyFunctor a).map ei
  let ej' := (cartesianStableFamilyFunctor b).map ej
  let c : cartesianStableFamily (cartesianStableFamily G (C.f i)) a ⟶
      cartesianStableFamily (cartesianStableFamily G (C.f j)) b :=
    (Pseudofunctor.DescentData.ofObj (F := stableMarkedFamilyPseudofunctor g n) (f := C.f) G).hom t a b ha hb
  let d : cartesianStableFamily (F C D i) a ⟶ cartesianStableFamily (F C D j) b :=
    D.hom t a b ha hb
  change ei' ≫ c = d ≫ ej'
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · change ((ei'.iso.hom ≫ c.iso.hom) ≫ pullback.fst (pullback.snd pG (C.f j)) b) ≫
          pullback.fst pG (C.f j) =
        ((d.iso.hom ≫ ej'.iso.hom) ≫ pullback.fst (pullback.snd pG (C.f j)) b) ≫
          pullback.fst pG (C.f j)
      have hcanon : c.iso.hom ≫ pullback.fst (pullback.snd pG (C.f j)) b ≫
          pullback.fst pG (C.f j) =
            pullback.fst (pullback.snd pG (C.f i)) a ≫ pullback.fst pG (C.f i) :=
        stableMarkedCanonicalDescentTransition_fst C.f G t a b ha hb
      have hei : ei'.iso.hom ≫ pullback.fst (pullback.snd pG (C.f i)) a =
          pullback.fst (p C D i) a ≫ ei.iso.hom := MarkedFamilyIso.cartesian_hom_fst ei a _ _
      have hej : ej'.iso.hom ≫ pullback.fst (pullback.snd pG (C.f j)) b =
          pullback.fst (p C D j) b ≫ ej.iso.hom := MarkedFamilyIso.cartesian_hom_fst ej b _ _
      let x := pullback.fst (p C D i) a
      let u := pullback.snd (p C D i) a
      let w : pullback (p C D i) a ⟶ chartOverlap C (p C D) i j :=
        pullback.lift x (u ≫ b) (by
          rw [← Category.assoc x, pullback.condition, Category.assoc u a, Category.assoc u b, ha, hb])
      have hwx : w ≫ chartOverlapFst C (p C D) i j = x := pullback.lift_fst _ _ _
      have hwy : w ≫ (zariskiDescentTransitions C D).map i j ≫
          chartOverlapFst C (p C D) j i = d.iso.hom ≫ pullback.fst (p C D j) b :=
        transition_on_base_pullback C D a b t ha hb
      have ho := cartesianEffectiveDescentFamily_overlap C (F C D)
        (zariskiDescentTransitions C D) (zariskiDescentTransitions_cocycle C D)
        (zariskiDescentTransitions_marks C D) i j
      have hrecovered :
          x ≫ ei.iso.hom ≫ pullback.fst pG (C.f i) =
            d.iso.hom ≫ pullback.fst (p C D j) b ≫ ej.iso.hom ≫ pullback.fst pG (C.f j) := by
        calc
          _ = w ≫ (chartOverlapFst C (p C D) i j ≫ ei.iso.hom ≫ pullback.fst pG (C.f i)) := by
            rw [← Category.assoc w, hwx]
          _ = w ≫ ((zariskiDescentTransitions C D).map i j ≫ chartOverlapFst C (p C D) j i ≫
              ej.iso.hom ≫ pullback.fst pG (C.f j)) := congrArg (fun v => w ≫ v) ho
          _ = (w ≫ (zariskiDescentTransitions C D).map i j ≫ chartOverlapFst C (p C D) j i) ≫
              ej.iso.hom ≫ pullback.fst pG (C.f j) := by simp only [Category.assoc]
          _ = _ := by rw [hwy, Category.assoc]
      calc
        _ = x ≫ ei.iso.hom ≫ pullback.fst pG (C.f i) := by
          simp only [Category.assoc]
          rw [hcanon, ← Category.assoc ei'.iso.hom, hei, Category.assoc]
        _ = _ := hrecovered
        _ = _ := by
          simp only [Category.assoc]
          rw [← Category.assoc ej'.iso.hom, hej, Category.assoc]
    · change ((ei' ≫ c).iso.hom ≫ pullback.fst (pullback.snd pG (C.f j)) b) ≫
        pullback.snd pG (C.f j) =
          ((d ≫ ej').iso.hom ≫ pullback.fst (pullback.snd pG (C.f j)) b) ≫
            pullback.snd pG (C.f j)
      have hel : (ei' ≫ c).iso.hom ≫ pullback.snd (pullback.snd pG (C.f j)) b =
          pullback.snd (p C D i) a := (ei' ≫ c).hom_over
      have her : (d ≫ ej').iso.hom ≫ pullback.snd (pullback.snd pG (C.f j)) b =
          pullback.snd (p C D i) a := (d ≫ ej').hom_over
      simp only [Category.assoc, pullback.condition]
      simpa only [Category.assoc] using congrArg (fun v => v ≫ b) (hel.trans her.symm)
  · exact (ei' ≫ c).hom_over.trans (d ≫ ej').hom_over.symm

/-- The Zariski comparison is an isomorphism of the actual descent data,
including its given maps on all schemes over each overlap. -/
def zariskiDescentStableMarkedDatumIso :
    D ≅ ((stableMarkedFamilyPseudofunctor g n).toDescentData C.f).obj
      (zariskiDescentStableMarkedFamily C D) :=
  Pseudofunctor.DescentData.isoMk (zariskiDescentStableMarkedFamilyIso C D)
    (by
      intro Y t i j a b ha hb
      exact zariski_recovery_compatibility C D t a b ha hb)

/-- Descent of the original stable marked family pseudofunctor is
effective on the actual Zariski topology. -/
theorem stableMarkedFamily_isStack_zariski (g n : ℕ) :
    (stableMarkedFamilyPseudofunctor g n).IsStack Scheme.zariskiTopology := by
  let := stableMarkedFamily_isPrestack_fppf g n
  apply Pseudofunctor.IsStack.of_isStackFor
  intro S R hR
  obtain ⟨C, hC⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hR
  have hf : (stableMarkedFamilyPseudofunctor g n).IsStackFor (Presieve.ofArrows C.X C.f) := by
    rw [Pseudofunctor.isStackFor_ofArrows_iff]
    let E := stableMarkedFamilyPseudofunctor g n
    have hcover : Sieve.ofArrows C.X C.f ∈ Scheme.fppfTopology S :=
      Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage _
        C.mem_grothendieckTopology
    let h := E.fullyFaithfulToDescentData (J := Scheme.fppfTopology) C.f hcover
    let := h.full
    let := h.faithful
    let : (E.toDescentData C.f).EssSurj :=
      ⟨fun D => ⟨zariskiDescentStableMarkedFamily C D,
        ⟨(zariskiDescentStableMarkedDatumIso C D).symm⟩⟩⟩
    exact {}
  exact Pseudofunctor.IsStackFor.of_le (stableMarkedFamilyPseudofunctor g n) hf
    (J := Scheme.fppfTopology)
    (Precoverage.generate_mem_toGrothendieck (Scheme.zariskiPrecoverage_le_fppfPrecoverage _ C.mem₀))
    hC

end WP.AlgebraicGeometry.MarkedCurves
