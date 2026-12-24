import Papers.WP.Proof.AlgebraicGeometry.StableFamilyBaseChangeCoherence

/-! Effective recovery of the original marked family along a split cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {g n : ℕ}

private def splitCechPair (u : T ⟶ S) (s : S ⟶ T) (hs : s ≫ u = 𝟙 S) :
    T ⟶ pullback u u :=
  pullback.lift (u ≫ s) (𝟙 T) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

/-- The split comparison is the original pair transition pulled back along
the section in its first coordinate and the identity in its second. -/
def splitStableMarkedFamilyIso (u : T ⟶ S) (s : S ⟶ T) (hs : s ≫ u = 𝟙 S)
    (F : StableMarkedCurveFamily T g n)
    (a : cartesianStableFamily F (pullback.fst u u) ≅
      cartesianStableFamily F (pullback.snd u u)) :
    cartesianStableFamily (cartesianStableFamily F s) u ≅ F := by
  let f : pullback u u ⟶ T := pullback.fst u u
  let b : pullback u u ⟶ T := pullback.snd u u
  let w := splitCechPair u s hs
  have hf : w ≫ f = u ≫ s := pullback.lift_fst _ _ _
  have hb : w ≫ b = 𝟙 T := pullback.lift_snd _ _ _
  exact (cartesianStableFamilyComposition s u).app F ≪≫
    eqToIso (congrArg (cartesianStableFamily F) hf.symm) ≪≫
    ((cartesianStableFamilyComposition f w).app F).symm ≪≫
    (cartesianStableFamilyFunctor w).mapIso a ≪≫
    (cartesianStableFamilyComposition b w).app F ≪≫
    eqToIso (congrArg (cartesianStableFamily F) hb) ≪≫
    cartesianStableFamilyIdentity.app F

section CechTransport

variable (u : T ⟶ S) (F : StableMarkedCurveFamily T g n)
  (a : cartesianStableFamily F (pullback.fst u u) ≅ cartesianStableFamily F (pullback.snd u u))

local notation "R" => pullback u u
local notation "p" => F.prestable.projection
local notation "X" => F.prestable.curve
local notation "f" => pullback.fst u u
local notation "b" => pullback.snd u u

/-- The target of the given Čech transition on an actual point of the
first pullback, expressed by its map into the original total scheme. -/
def stableMarkedCechTransport {V : Scheme.{0}} (w : V ⟶ R) (v : V ⟶ X)
    (hv : v ≫ p = w ≫ f) : V ⟶ X :=
  pullback.lift v w hv ≫ a.hom.iso.hom ≫ pullback.fst p b

@[reassoc]
theorem stableMarkedCechTransport_over {V : Scheme.{0}} (w : V ⟶ R) (v : V ⟶ X)
    (hv : v ≫ p = w ≫ f) : stableMarkedCechTransport u F a w v hv ≫ p = w ≫ b := by
  change (pullback.lift v w hv ≫ a.hom.iso.hom ≫ pullback.fst p b) ≫ p = _
  rw [Category.assoc, Category.assoc, pullback.condition]
  have ho : a.hom.iso.hom ≫ pullback.snd p b = pullback.snd p f := a.hom.hom_over
  rw [← Category.assoc a.hom.iso.hom, ho, pullback.lift_snd_assoc]

theorem stableMarkedCechTransport_precomp {V W : Scheme.{0}} (k : W ⟶ V)
    (w : V ⟶ R) (v : V ⟶ X) (hv : v ≫ p = w ≫ f) :
    k ≫ stableMarkedCechTransport u F a w v hv =
    stableMarkedCechTransport u F a (k ≫ w) (k ≫ v) (by
      simpa only [Category.assoc] using congrArg (k ≫ ·) hv) := by
  have hl : k ≫ pullback.lift v w hv =
      pullback.lift (k ≫ v) (k ≫ w) (by simpa only [Category.assoc] using congrArg (k ≫ ·) hv) :=
    pullback.hom_ext (by simp) (by simp)
  unfold stableMarkedCechTransport
  simp only [← hl, Category.assoc]

private abbrev cechTriple := pullback (f ≫ u) u

private abbrev cechPair01 : cechTriple u ⟶ R := pullback.fst (f ≫ u) u

private def cechPair02 : cechTriple u ⟶ R :=
  pullback.lift (cechPair01 u ≫ f) (pullback.snd (f ≫ u) u)
    (by rw [Category.assoc, pullback.condition])

private def cechPair12 : cechTriple u ⟶ R :=
  pullback.lift (cechPair01 u ≫ b) (pullback.snd (f ≫ u) u)
    (by
      calc
        (cechPair01 u ≫ b) ≫ u = cechPair01 u ≫ b ≫ u := Category.assoc _ _ _
        _ = cechPair01 u ≫ f ≫ u := congrArg (cechPair01 u ≫ ·) pullback.condition.symm
        _ = pullback.snd (f ≫ u) u ≫ u := pullback.condition)

@[reassoc, simp]
private theorem cechPair02_fst : cechPair02 u ≫ f = cechPair01 u ≫ f :=
  pullback.lift_fst _ _ _

@[reassoc, simp]
private theorem cechPair12_fst : cechPair12 u ≫ f = cechPair01 u ≫ b :=
  pullback.lift_fst _ _ _

/-- The usual triple-overlap equation, expressed by the underlying maps into
the original curve. The morphisms are already over the same triple overlap. -/
def StableMarkedCechCocycle : Prop :=
  let V := pullback p (cechPair01 u ≫ f)
  let z : V ⟶ cechTriple u := pullback.snd _ _
  let x : V ⟶ X := pullback.fst _ _
  have hx : x ≫ p = (z ≫ cechPair01 u) ≫ f := by
    rw [Category.assoc, ← pullback.condition]
  let y := stableMarkedCechTransport u F a (z ≫ cechPair01 u) x hx
  stableMarkedCechTransport u F a (z ≫ cechPair12 u) y (by
    rw [stableMarkedCechTransport_over, Category.assoc, Category.assoc, cechPair12_fst]) =
  stableMarkedCechTransport u F a (z ≫ cechPair02 u) x (by
    rw [hx, Category.assoc, Category.assoc, cechPair02_fst])

/-- The universal triple-overlap equation pulls back to any original
test scheme and any point of the first curve above it. -/
theorem stableMarkedCechTransport_comp {V : Scheme.{0}} (h : StableMarkedCechCocycle u F a)
    (z : V ⟶ cechTriple u) (x : V ⟶ X) (hx : x ≫ p = (z ≫ cechPair01 u) ≫ f) :
    let y := stableMarkedCechTransport u F a (z ≫ cechPair01 u) x hx
    stableMarkedCechTransport u F a (z ≫ cechPair12 u) y (by
      rw [stableMarkedCechTransport_over, Category.assoc, Category.assoc, cechPair12_fst]) =
    stableMarkedCechTransport u F a (z ≫ cechPair02 u) x (by
      rw [hx, Category.assoc, Category.assoc, cechPair02_fst]) := by
  let V₀ := pullback p (cechPair01 u ≫ f)
  let m : V ⟶ V₀ := pullback.lift x z (by simpa only [Category.assoc] using hx)
  have H := congrArg (m ≫ ·) h
  simpa only [stableMarkedCechTransport_precomp, ← Category.assoc, pullback.lift_fst,
    pullback.lift_snd, m] using H

/-- The triple equation holds on any three pair overlaps whose adjacent
projections agree on the same test scheme. -/
theorem stableMarkedCechTransport_triangle {V : Scheme.{0}}
    (h : StableMarkedCechCocycle u F a) (w₀₁ w₁₂ w₀₂ : V ⟶ R)
    (h₁ : w₀₁ ≫ b = w₁₂ ≫ f) (h₂ : w₁₂ ≫ b = w₀₂ ≫ b)
    (h₀ : w₀₁ ≫ f = w₀₂ ≫ f) (x : V ⟶ X) (hx : x ≫ p = w₀₁ ≫ f) :
    let y := stableMarkedCechTransport u F a w₀₁ x hx
    stableMarkedCechTransport u F a w₁₂ y
      ((stableMarkedCechTransport_over u F a w₀₁ x hx).trans h₁) =
        stableMarkedCechTransport u F a w₀₂ x (hx.trans h₀) := by
  have hbase : f ≫ u = b ≫ u := pullback.condition
  let z : V ⟶ cechTriple u := pullback.lift w₀₁ (w₁₂ ≫ b) (by
    calc
      w₀₁ ≫ f ≫ u = w₀₁ ≫ b ≫ u := congrArg (w₀₁ ≫ ·) hbase
      _ = (w₀₁ ≫ b) ≫ u := (Category.assoc _ _ _).symm
      _ = (w₁₂ ≫ f) ≫ u := congrArg (· ≫ u) h₁
      _ = (w₁₂ ≫ b) ≫ u := by simp only [Category.assoc, hbase])
  have hz₀₁ : z ≫ cechPair01 u = w₀₁ := pullback.lift_fst _ _ _
  have hzbase : z ≫ pullback.snd (f ≫ u) u = w₁₂ ≫ b := pullback.lift_snd _ _ _
  have hz₁₂ : z ≫ cechPair12 u = w₁₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, cechPair12_fst, ← Category.assoc, hz₀₁, h₁]
    · have hb : cechPair12 u ≫ b = pullback.snd (f ≫ u) u := pullback.lift_snd _ _ _
      rw [Category.assoc, hb, hzbase]
  have hz₀₂ : z ≫ cechPair02 u = w₀₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, cechPair02_fst, ← Category.assoc, hz₀₁, h₀]
    · have hb : cechPair02 u ≫ b = pullback.snd (f ≫ u) u := pullback.lift_snd _ _ _
      rw [Category.assoc, hb, hzbase, h₂]
  have hx' : x ≫ p = (z ≫ cechPair01 u) ≫ f := by simpa only [hz₀₁] using hx
  simpa only [hz₀₁, hz₁₂, hz₀₂] using stableMarkedCechTransport_comp u F a h z x hx'

/-- On the diagonal the recovered point is the same point of the initial
marked total scheme. -/
theorem stableMarkedCechTransport_diagonal {V : Scheme.{0}}
    (h : StableMarkedCechCocycle u F a) (w : V ⟶ R) (hw : w ≫ f = w ≫ b)
    (x : V ⟶ X) (hx : x ≫ p = w ≫ f) : stableMarkedCechTransport u F a w x hx = x := by
  let y := stableMarkedCechTransport u F a w x hx
  have hy : y ≫ p = w ≫ f := (stableMarkedCechTransport_over u F a w x hx).trans hw.symm
  have hcomp : stableMarkedCechTransport u F a w y hy = y :=
    stableMarkedCechTransport_triangle u F a h w w w hw.symm rfl rfl x hx
  have hOver : a.hom.iso.hom ≫ pullback.snd p b = pullback.snd p f := a.hom.hom_over
  have ht : (pullback.lift y w hy) ≫ a.hom.iso.hom =
      (pullback.lift x w hx) ≫ a.hom.iso.hom := by
    apply pullback.hom_ext
    · simpa only [y, stableMarkedCechTransport, Category.assoc] using hcomp
    · simp only [Category.assoc, hOver, pullback.lift_snd]
  have hi := (cancel_mono a.hom.iso.hom).mp ht
  simpa only [pullback.lift_fst] using congrArg (· ≫ pullback.fst p f) hi

private theorem stableHom_comp_total {B : Scheme.{0}} {E G H : StableMarkedCurveFamily B g n}
    (e : E ⟶ G) (d : G ⟶ H) : (e ≫ d).iso.hom = e.iso.hom ≫ d.iso.hom :=
  rfl

private theorem stableFamily_pullback_eqToIso {B A : Scheme.{0}}
    (E : StableMarkedCurveFamily A g n) {f₀ f₁ : B ⟶ A} (h : f₀ = f₁) :
    (eqToIso (congrArg (cartesianStableFamily E) h)).hom.iso.hom =
      eqToHom (congrArg (fun k : B ⟶ A => pullback E.prestable.projection k) h) := by
  subst f₁
  rfl

private theorem pullbackCongr_fst_snd {B A Y : Scheme.{0}}
    (q : Y ⟶ A) {f₀ f₁ : B ⟶ A} (h : f₀ = f₁) :
    (eqToHom (congrArg (fun k : B ⟶ A => pullback q k) h) ≫ pullback.fst q f₁ = pullback.fst q f₀) ∧
    (eqToHom (congrArg (fun k : B ⟶ A => pullback q k) h) ≫ pullback.snd q f₁ =
      pullback.snd q f₀) := by
  subst f₁
  simp

set_option maxHeartbeats 1500000 in
-- The iterated pullback and its equality transport require additional definitional reduction.
/-- The split comparison has the exact prescribed total map obtained
from the original pair transition. -/
theorem splitStableMarkedFamilyIso_total (s : S ⟶ T) (hs : s ≫ u = 𝟙 S) :
    let P := pullback (pullback.snd p s) u
    let q : P ⟶ T := pullback.snd (pullback.snd p s) u
    let x : P ⟶ X := pullback.fst (pullback.snd p s) u ≫ pullback.fst p s
    let w := splitCechPair u s hs
    ∃ hx : x ≫ p = (q ≫ w) ≫ f,
      (splitStableMarkedFamilyIso u s hs F a).hom.iso.hom =
        stableMarkedCechTransport u F a (q ≫ w) x hx := by
  dsimp only
  let q := pullback.snd (pullback.snd p s) u
  let x := pullback.fst (pullback.snd p s) u ≫ pullback.fst p s
  let w := splitCechPair u s hs
  have hf : w ≫ f = u ≫ s := pullback.lift_fst _ _ _
  have hb : w ≫ b = 𝟙 T := pullback.lift_snd _ _ _
  have hx : x ≫ p = (q ≫ w) ≫ f := by
    rw [Category.assoc, Category.assoc, hf]
    rw [pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]
  refine ⟨hx, ?_⟩
  let a₁ := (cartesianStableFamilyComposition s u).app F
  let a₂ := (cartesianStableFamilyComposition f w).app F
  let a₃ := (cartesianStableFamilyComposition b w).app F
  let a₀ := cartesianStableFamilyIdentity.app F
  let L := (a₁ ≪≫ eqToIso (congrArg (cartesianStableFamily F) hf.symm) ≪≫ a₂.symm).hom.iso.hom
  let D := (a₃ ≪≫ eqToIso (congrArg (cartesianStableFamily F) hb) ≪≫ a₀).hom.iso.hom
  let e := iteratedPullbackIso p f w
  have eX : e.inv ≫ pullback.fst (pullback.snd p f) w ≫ pullback.fst p f =
      pullback.fst p (w ≫ f) := by
    rw [← iteratedPullbackIso_fst p f w]
    simp only [e, Iso.inv_hom_id_assoc]
  have eR : e.inv ≫ pullback.fst (pullback.snd p f) w ≫ pullback.snd p f =
      pullback.snd p (w ≫ f) ≫ w := by
    rw [pullback.condition, ← Category.assoc, ← iteratedPullbackIso_snd p f w]
    simp only [e, Iso.inv_hom_id_assoc]
  have ht₁ : a₁.hom.iso.hom = (iteratedPullbackIso p s u).hom := rfl
  have ht₂ : a₂.symm.hom.iso.hom = e.inv := rfl
  have ht₃ : a₃.hom.iso.hom = (iteratedPullbackIso p b w).hom := rfl
  have ht₀ : a₀.hom.iso.hom = pullback.fst p (𝟙 T) := rfl
  have hhf := stableFamily_pullback_eqToIso F hf.symm
  have hhb := stableFamily_pullback_eqToIso F hb
  have hL : L ≫ pullback.fst (pullback.snd p f) w = pullback.lift x (q ≫ w) hx := by
    apply pullback.hom_ext
    · simp only [L, Iso.trans_hom, stableHom_comp_total, Category.assoc, pullback.lift_fst]
      rw [ht₁, ht₂, hhf, eX, (pullbackCongr_fst_snd p hf.symm).1, iteratedPullbackIso_fst]
    · simp only [L, Iso.trans_hom, stableHom_comp_total, Category.assoc, pullback.lift_snd]
      rw [ht₁, ht₂, hhf, eR, ← Category.assoc (eqToHom _), (pullbackCongr_fst_snd p hf.symm).2,
        ← Category.assoc, iteratedPullbackIso_snd]
  have hD : D = pullback.fst (pullback.snd p b) w ≫ pullback.fst p b := by
    simp only [D, Iso.trans_hom, stableHom_comp_total]
    rw [ht₃, ht₀, hhb, (pullbackCongr_fst_snd p hb).1, iteratedPullbackIso_fst]
  have hm : ((cartesianStableFamilyFunctor w).map a.hom).iso.hom ≫
      pullback.fst (pullback.snd p b) w =
        pullback.fst (pullback.snd p f) w ≫ a.hom.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst a.hom w _ _
  change L ≫ ((cartesianStableFamilyFunctor w).map a.hom).iso.hom ≫ D = _
  rw [hD, ← Category.assoc ((cartesianStableFamilyFunctor w).map a.hom).iso.hom, hm]
  rw [Category.assoc (pullback.fst (pullback.snd p f) w), ← Category.assoc L, hL]
  rfl

private def splitCechTriple {V : Scheme.{0}} (s : S ⟶ T) (hs : s ≫ u = 𝟙 S)
    (z : V ⟶ R) : V ⟶ cechTriple u :=
  pullback.lift (z ≫ f ≫ splitCechPair u s hs) (z ≫ b) (by
    have h : splitCechPair u s hs ≫ f = u ≫ s := pullback.lift_fst _ _ _
    have hc : f ≫ u = b ≫ u := pullback.condition
    rw [Category.assoc, Category.assoc, ← Category.assoc (splitCechPair u s hs), h,
      Category.assoc (u : T ⟶ S), hs, Category.comp_id]
    exact (Category.assoc z f u).symm ▸ (congrArg (z ≫ ·) hc).trans (Category.assoc z b u).symm)

@[reassoc, simp]
private theorem splitCechTriple_pair01 {V : Scheme.{0}} (s : S ⟶ T) (hs : s ≫ u = 𝟙 S)
    (z : V ⟶ R) : splitCechTriple u s hs z ≫ cechPair01 u = z ≫ f ≫ splitCechPair u s hs :=
  pullback.lift_fst _ _ _

@[reassoc, simp]
private theorem splitCechTriple_pair12 {V : Scheme.{0}} (s : S ⟶ T) (hs : s ≫ u = 𝟙 S)
    (z : V ⟶ R) : splitCechTriple u s hs z ≫ cechPair12 u = z := by
  have h : splitCechPair u s hs ≫ b = 𝟙 T := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, cechPair12_fst, ← Category.assoc, splitCechTriple_pair01,
      Category.assoc, Category.assoc, h, Category.comp_id]
  · rw [Category.assoc, show cechPair12 u ≫ b = pullback.snd (f ≫ u) u from
      pullback.lift_snd _ _ _]
    exact pullback.lift_snd _ _ _

@[reassoc, simp]
private theorem splitCechTriple_pair02 {V : Scheme.{0}} (s : S ⟶ T) (hs : s ≫ u = 𝟙 S)
    (z : V ⟶ R) : splitCechTriple u s hs z ≫ cechPair02 u = z ≫ b ≫ splitCechPair u s hs := by
  have hf : splitCechPair u s hs ≫ f = u ≫ s := pullback.lift_fst _ _ _
  have hb : splitCechPair u s hs ≫ b = 𝟙 T := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, cechPair02_fst, ← Category.assoc, splitCechTriple_pair01]
    simp only [Category.assoc, hf, pullback.condition_assoc]
  · rw [Category.assoc, show cechPair02 u ≫ b = pullback.snd (f ≫ u) u from
      pullback.lift_snd _ _ _]
    rw [show splitCechTriple u s hs z ≫ pullback.snd (f ≫ u) u = z ≫ b from
      pullback.lift_snd _ _ _]
    simp only [Category.assoc, hb, Category.comp_id]

/-- The canonical pair transition of the actual pullback of a family
over the original base. -/
def stableMarkedCartesianCechTransition (G : StableMarkedCurveFamily S g n) :
    cartesianStableFamily (cartesianStableFamily G u) f ≅
      cartesianStableFamily (cartesianStableFamily G u) b :=
  (cartesianStableFamilyComposition u f).app G ≪≫
    eqToIso (congrArg (cartesianStableFamily G) pullback.condition) ≪≫
    ((cartesianStableFamilyComposition u b).app G).symm

set_option maxHeartbeats 1500000 in
-- The comparison computes through three fibre functors and two iterated pullbacks.
/-- The canonical transition preserves the map to the original total scheme. -/
theorem stableMarkedCartesianCechTransition_total (G : StableMarkedCurveFamily S g n) :
    let q_G := G.prestable.projection
    (stableMarkedCartesianCechTransition u G).hom.iso.hom ≫
      pullback.fst (pullback.snd q_G u) b ≫ pullback.fst q_G u =
        pullback.fst (pullback.snd q_G u) f ≫ pullback.fst q_G u := by
  dsimp only
  let q_G := G.prestable.projection
  let e := iteratedPullbackIso q_G u b
  have he : e.inv ≫ pullback.fst (pullback.snd q_G u) b ≫ pullback.fst q_G u =
      pullback.fst q_G (b ≫ u) := by
    rw [← iteratedPullbackIso_fst q_G u b]
    simp only [e, Iso.inv_hom_id_assoc]
  have h : f ≫ u = b ≫ u := pullback.condition
  have hL : ((cartesianStableFamilyComposition u f).app G).hom.iso.hom =
      (iteratedPullbackIso q_G u f).hom := rfl
  have hR : ((cartesianStableFamilyComposition u b).app G).symm.hom.iso.hom = e.inv := rfl
  have hM := stableFamily_pullback_eqToIso G h
  simp only [stableMarkedCartesianCechTransition, Iso.trans_hom, stableHom_comp_total,
    Category.assoc]
  rw [hL, hR, hM, he, (pullbackCongr_fst_snd q_G h).1, iteratedPullbackIso_fst]

set_option maxHeartbeats 1500000 in
-- The pair and triple pullback diagrams involve several dependent projection types.
/-- The recovered family induces the original transition on the actual
pair overlap for a split cover with its Čech cocycle. -/
theorem splitStableMarkedFamilyIso_compatible (s : S ⟶ T) (hs : s ≫ u = 𝟙 S)
    (h : StableMarkedCechCocycle u F a) :
    (cartesianStableFamilyFunctor f).mapIso (splitStableMarkedFamilyIso u s hs F a) ≪≫ a =
      stableMarkedCartesianCechTransition u (cartesianStableFamily F s) ≪≫
        (cartesianStableFamilyFunctor b).mapIso (splitStableMarkedFamilyIso u s hs F a) := by
  let G := cartesianStableFamily F s
  let q₀ := G.prestable.projection
  let P := pullback q₀ u
  let q : P ⟶ T := pullback.snd q₀ u
  let x : P ⟶ X := pullback.fst q₀ u ≫ pullback.fst p s
  let w := splitCechPair u s hs
  let V := pullback q f
  let k : V ⟶ P := pullback.fst q f
  let z : V ⟶ R := pullback.snd q f
  let k' : pullback q b ⟶ P := pullback.fst q b
  let phi := splitStableMarkedFamilyIso u s hs F a
  let c := (stableMarkedCartesianCechTransition u G).hom.iso.hom
  let l := ((cartesianStableFamilyFunctor f).map phi.hom).iso.hom
  let r := ((cartesianStableFamilyFunctor b).map phi.hom).iso.hom
  have hqk : k ≫ q = z ≫ f := pullback.condition
  have hc : c ≫ pullback.snd q b = z :=
    (stableMarkedCartesianCechTransition u G).hom.hom_over
  have hqk' : c ≫ k' ≫ q = z ≫ b := by
    rw [pullback.condition, ← Category.assoc, hc]
  have hxk : c ≫ k' ≫ x = k ≫ x := by
    change c ≫ k' ≫ pullback.fst q₀ u ≫ pullback.fst p s =
      k ≫ pullback.fst q₀ u ≫ pullback.fst p s
    rw [← Category.assoc k, ← Category.assoc k', ← Category.assoc c,
      stableMarkedCartesianCechTransition_total u G]
  have hf : l ≫ pullback.fst p f = k ≫ phi.hom.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst phi.hom f _ _
  have hb : r ≫ pullback.fst p b = k' ≫ phi.hom.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst phi.hom b _ _
  have hl : l ≫ pullback.snd p f = z :=
    ((cartesianStableFamilyFunctor f).map phi.hom).hom_over
  have hr : r ≫ pullback.snd p b = pullback.snd q b :=
    ((cartesianStableFamilyFunctor b).map phi.hom).hom_over
  have hPhi : phi.hom.iso.hom ≫ p = q := phi.hom.hom_over
  have hStart : (k ≫ phi.hom.iso.hom) ≫ p = z ≫ f := by
    rw [Category.assoc, hPhi, hqk]
  have hlift : l = pullback.lift (k ≫ phi.hom.iso.hom) z hStart :=
    pullback.hom_ext (hf.trans (pullback.lift_fst _ _ _).symm)
      (hl.trans (pullback.lift_snd _ _ _).symm)
  obtain ⟨hx, hTotal⟩ := splitStableMarkedFamilyIso_total u F a s hs
  have hTotal' : phi.hom.iso.hom = stableMarkedCechTransport u F a (q ≫ w) x hx := hTotal
  let Z := splitCechTriple u s hs z
  have hW1 : k ≫ (q ≫ w) = Z ≫ cechPair01 u := by
    change _ = splitCechTriple u s hs z ≫ cechPair01 u
    rw [splitCechTriple_pair01, ← Category.assoc, hqk]
    exact Category.assoc z f w
  have hW2 : (c ≫ k') ≫ (q ≫ w) = Z ≫ cechPair02 u := by
    change _ = splitCechTriple u s hs z ≫ cechPair02 u
    rw [splitCechTriple_pair02, Category.assoc, ← Category.assoc k', ← Category.assoc c, hqk',
      Category.assoc]
  have hX2 : (c ≫ k') ≫ x = k ≫ x := (Category.assoc _ _ _).trans hxk
  have hStart' : (k ≫ x) ≫ p = (Z ≫ cechPair01 u) ≫ f := by
    rw [← hW1]
    exact (Category.assoc _ _ _).trans ((congrArg (k ≫ ·) hx).trans (Category.assoc _ _ _).symm)
  have hFirst : k ≫ phi.hom.iso.hom =
      stableMarkedCechTransport u F a (Z ≫ cechPair01 u) (k ≫ x) hStart' := by
    rw [hTotal', stableMarkedCechTransport_precomp]
    simp only [hW1]
  have hRight : (c ≫ k') ≫ phi.hom.iso.hom =
      stableMarkedCechTransport u F a (Z ≫ cechPair02 u) (k ≫ x) (by
        rw [hStart', Category.assoc, Category.assoc, cechPair02_fst]) := by
    rw [hTotal', stableMarkedCechTransport_precomp]
    simp only [hW2, hX2]
  apply Iso.ext
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  change l ≫ a.hom.iso.hom = c ≫ r
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hb, ← Category.assoc c, hRight,
      hlift]
    change stableMarkedCechTransport u F a z (k ≫ phi.hom.iso.hom) hStart = _
    have HC := stableMarkedCechTransport_comp u F a h Z (k ≫ x) hStart'
    dsimp only at HC
    simpa only [Z, splitCechTriple_pair12, ← hFirst] using HC
  · have hA : a.hom.iso.hom ≫ pullback.snd p b = pullback.snd p f := a.hom.hom_over
    rw [Category.assoc, Category.assoc, hA, hl, hr, hc]

/-- The actual stable marked datum on a split cover is effective, with
its originally supplied isomorphism on the pair overlap. -/
theorem stableMarkedSplitDescent_effective (s : S ⟶ T) (hs : s ≫ u = 𝟙 S)
    (h : StableMarkedCechCocycle u F a) :
    ∃ (G : StableMarkedCurveFamily S g n) (e : cartesianStableFamily G u ≅ F),
      (cartesianStableFamilyFunctor f).mapIso e ≪≫ a =
        stableMarkedCartesianCechTransition u G ≪≫ (cartesianStableFamilyFunctor b).mapIso e :=
  ⟨cartesianStableFamily F s, splitStableMarkedFamilyIso u s hs F a,
    splitStableMarkedFamilyIso_compatible u F a s hs h⟩

end CechTransport

end WP.AlgebraicGeometry.MarkedCurves
