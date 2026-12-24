import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFaithfullyFlatIsoDescent
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedModuliPseudofunctor

/-! Morphism descent for the actual marked curves on the Čech overlap of
a base change. The two tests use projections to the original total scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T X Y : Scheme.{0}}

/-- The base map of the Čech overlap of a cover. -/
private abbrev cechBase (u : T ⟶ S) : pullback u u ⟶ S :=
  pullback.fst u u ≫ u

private def cechRestriction (p : X ⟶ S) (u : T ⟶ S) (k : pullback u u ⟶ T)
    (hk : k ≫ u = cechBase u) : pullback p (cechBase u) ⟶ pullback p u :=
  pullback.lift (pullback.fst p (cechBase u)) (pullback.snd p (cechBase u) ≫ k) (by
    rw [Category.assoc, hk, pullback.condition])

private def cechFirst (p : X ⟶ S) (u : T ⟶ S) : pullback p (cechBase u) ⟶ pullback p u :=
  cechRestriction p u (pullback.fst u u) rfl

private def cechSecond (p : X ⟶ S) (u : T ⟶ S) : pullback p (cechBase u) ⟶ pullback p u :=
  cechRestriction p u (pullback.snd u u) (pullback.condition (f := u) (g := u)).symm

private theorem cechRestriction_fst (p : X ⟶ S) (u : T ⟶ S) (k : pullback u u ⟶ T)
    (hk : k ≫ u = cechBase u) :
    cechRestriction p u k hk ≫ pullback.fst p u = pullback.fst p (cechBase u) :=
  pullback.lift_fst _ _ _

private theorem cechRestriction_snd (p : X ⟶ S) (u : T ⟶ S) (k : pullback u u ⟶ T)
    (hk : k ≫ u = cechBase u) :
    cechRestriction p u k hk ≫ pullback.snd p u = pullback.snd p (cechBase u) ≫ k :=
  pullback.lift_snd _ _ _

/-- The two evaluations of the morphism on the true base overlap agree
after projection to the original target scheme. -/
def agreesOnMarkedBaseOverlap (p : X ⟶ S) (q : Y ⟶ S) (u : T ⟶ S)
    (a : pullback p u ⟶ pullback q u) : Prop :=
  cechFirst p u ≫ a ≫ pullback.fst q u = cechSecond p u ≫ a ≫ pullback.fst q u

/-- Restricting to the two base legs tests precisely the total-space
kernel-pair equality required by the effective epimorphism. -/
theorem agreesOnMarkedBaseOverlap_iff (p : X ⟶ S) (q : Y ⟶ S) (u : T ⟶ S)
    (a : pullback p u ⟶ pullback q u) :
    agreesOnMarkedBaseOverlap p q u a ↔
      pullback.fst (pullback.fst p u) (pullback.fst p u) ≫ a ≫ pullback.fst q u =
      pullback.snd (pullback.fst p u) (pullback.fst p u) ≫ a ≫ pullback.fst q u := by
  let x := pullback.fst p u
  let y := pullback.snd p u
  let l := pullback.fst x x
  let r := pullback.snd x x
  have hBase : (l ≫ y) ≫ u = (r ≫ y) ≫ u := by
    calc
      (l ≫ y) ≫ u = (l ≫ x) ≫ p := by
        simp only [Category.assoc, x, y, pullback.condition]
      _ = (r ≫ x) ≫ p := by rw [pullback.condition (f := x) (g := x)]
      _ = (r ≫ y) ≫ u := by
        simp only [Category.assoc, x, y, pullback.condition]
  let d := pullback.lift (l ≫ y) (r ≫ y) hBase
  have hd : (l ≫ x) ≫ p = d ≫ cechBase u := by
    change (l ≫ x) ≫ p = d ≫ pullback.fst u u ≫ u
    rw [← Category.assoc d, pullback.lift_fst, Category.assoc, pullback.condition (f := p) (g := u)]
    exact (Category.assoc l y u).symm
  let w := pullback.lift (l ≫ x) d hd
  have wFirst : w ≫ cechFirst p u = l := by
    apply pullback.hom_ext
    · rw [Category.assoc, cechFirst, cechRestriction_fst, pullback.lift_fst]
    · rw [Category.assoc, cechFirst, cechRestriction_snd, ← Category.assoc,
        pullback.lift_snd, pullback.lift_fst]
  have wSecond : w ≫ cechSecond p u = r := by
    apply pullback.hom_ext
    · rw [Category.assoc, cechSecond, cechRestriction_fst, pullback.lift_fst,
        pullback.condition (f := x) (g := x)]
    · rw [Category.assoc, cechSecond, cechRestriction_snd, ← Category.assoc,
        pullback.lift_snd, pullback.lift_snd]
  constructor
  · intro h
    have hh := congrArg (fun m : pullback p (cechBase u) ⟶ Y => w ≫ m) h
    simpa only [← Category.assoc, wFirst, wSecond] using hh
  · intro h
    unfold agreesOnMarkedBaseOverlap
    have hc : cechFirst p u ≫ x = cechSecond p u ≫ x := by
      rw [cechFirst, cechSecond, cechRestriction_fst, cechRestriction_fst]
    let v := pullback.lift (cechFirst p u) (cechSecond p u) hc
    have hvF : v ≫ pullback.fst x x = cechFirst p u := pullback.lift_fst _ _ _
    have hvS : v ≫ pullback.snd x x = cechSecond p u := pullback.lift_snd _ _ _
    change l ≫ a ≫ pullback.fst q u = r ≫ a ≫ pullback.fst q u at h
    calc
      cechFirst p u ≫ a ≫ pullback.fst q u = v ≫ (l ≫ a ≫ pullback.fst q u) := by
        rw [← hvF, Category.assoc]
      _ = v ≫ (r ≫ a ≫ pullback.fst q u) := congrArg (fun m => v ≫ m) h
      _ = _ := by rw [← hvS, Category.assoc]

/-- A morphism between the two actual Cartesian stable families comes
from a unique original morphism precisely when its Čech restrictions agree. -/
theorem stableMarkedCurveIso_descend_iff_etale {g n : ℕ}
    (u : T ⟶ S) [Etale u] [Surjective u]
    (F G : StableMarkedCurveFamily S g n)
    (A : cartesianStableFamily F u ⟶ cartesianStableFamily G u) :
    (∃! a : F ⟶ G, (cartesianStableFamilyFunctor u).map a = A) ↔
      agreesOnMarkedBaseOverlap F.prestable.projection G.prestable.projection u A.iso.hom := by
  let p := F.prestable.projection
  let q := G.prestable.projection
  rw [agreesOnMarkedBaseOverlap_iff]
  constructor
  · rintro ⟨a, ha, _⟩
    subst A
    change pullback.fst (pullback.fst p u) (pullback.fst p u) ≫
        (a.cartesian u F.prestable.section_eq G.prestable.section_eq).iso.hom ≫ pullback.fst q u =
      pullback.snd (pullback.fst p u) (pullback.fst p u) ≫
        (a.cartesian u F.prestable.section_eq G.prestable.section_eq).iso.hom ≫ pullback.fst q u
    have ha' : (a.cartesian u F.prestable.section_eq G.prestable.section_eq).iso.hom ≫
        pullback.fst q u = pullback.fst p u ≫ a.iso.hom :=
      MarkedFamilyIso.cartesian_hom_fst a u F.prestable.section_eq G.prestable.section_eq
    simp only [ha']
    have h := congrArg (fun f => f ≫ a.iso.hom) (pullback.condition
      (f := pullback.fst p u) (g := pullback.fst p u))
    simpa only [Category.assoc] using h
  · exact stableMarkedCurveIso_descend_etale u F G A

/-- Original morphisms are equivalent to actual morphisms over the cover
whose two restrictions to the Čech overlap agree. -/
def stableMarkedCechIsoEquiv {g n : ℕ} (u : T ⟶ S) [Etale u] [Surjective u]
    (F G : StableMarkedCurveFamily S g n) :
    (F ⟶ G) ≃
      {A : cartesianStableFamily F u ⟶ cartesianStableFamily G u //
        agreesOnMarkedBaseOverlap F.prestable.projection G.prestable.projection u A.iso.hom} := by
  let f := cartesianStableFamilyFunctor (g := g) (n := n) u
  have hinj : Function.Injective (f.map (X := F) (Y := G)) := by
    intro a b h
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    let p := F.prestable.projection
    let q := G.prestable.projection
    have hh := congrArg (fun A : cartesianStableFamily F u ⟶ cartesianStableFamily G u =>
      A.iso.hom ≫ pullback.fst q u) h
    change (a.cartesian u F.prestable.section_eq G.prestable.section_eq).iso.hom ≫ pullback.fst q u =
      (b.cartesian u F.prestable.section_eq G.prestable.section_eq).iso.hom ≫ pullback.fst q u at hh
    have ha : (a.cartesian u F.prestable.section_eq G.prestable.section_eq).iso.hom ≫
        pullback.fst q u = pullback.fst p u ≫ a.iso.hom :=
      MarkedFamilyIso.cartesian_hom_fst a u _ _
    have hb : (b.cartesian u F.prestable.section_eq G.prestable.section_eq).iso.hom ≫
        pullback.fst q u = pullback.fst p u ≫ b.iso.hom :=
      MarkedFamilyIso.cartesian_hom_fst b u _ _
    rw [ha, hb] at hh
    exact (cancel_epi (pullback.fst p u)).mp hh
  let toCompatible (a : F ⟶ G) :
      {A : cartesianStableFamily F u ⟶ cartesianStableFamily G u //
        agreesOnMarkedBaseOverlap F.prestable.projection G.prestable.projection u A.iso.hom} :=
    ⟨f.map a, (stableMarkedCurveIso_descend_iff_etale u F G (f.map a)).mp
      ⟨a, rfl, fun b hb => hinj hb⟩⟩
  refine Equiv.ofBijective toCompatible ⟨?_, ?_⟩
  · intro a b h
    exact hinj (congrArg Subtype.val h)
  · intro A
    obtain ⟨a, ha, _⟩ := (stableMarkedCurveIso_descend_iff_etale u F G A.val).mpr A.property
    exact ⟨a, Subtype.ext ha⟩

end WP.AlgebraicGeometry.MarkedCurves
