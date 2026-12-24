import Papers.WP.Proof.AlgebraicGeometry.StableMarkedLocallySplitDescent
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedOpenDescent

/-! Recovery of the original family from the charts glued along local sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {g n : ℕ} (u : T ⟶ S) (F : StableMarkedCurveFamily T g n)
  (a : cartesianStableFamily F (pullback.fst u u) ≅ cartesianStableFamily F (pullback.snd u u))

local notation "p" => F.prestable.projection
local notation "X" => F.prestable.curve
local notation "R" => pullback u u
local notation "f" => pullback.fst u u
local notation "b" => pullback.snd u u

/-- The given transition on a test scheme of the original Čech overlap. -/
def stableMarkedCechComparison {V : Scheme.{0}} (w : V ⟶ R) :
    cartesianStableFamily F (w ≫ f) ≅ cartesianStableFamily F (w ≫ b) :=
  ((cartesianStableFamilyComposition f w).app F).symm ≪≫
    (cartesianStableFamilyFunctor w).mapIso a ≪≫ (cartesianStableFamilyComposition b w).app F

private theorem stableMap_comp_total {B : Scheme.{0}} {E G H : StableMarkedCurveFamily B g n}
    (e : E ⟶ G) (d : G ⟶ H) : (e ≫ d).iso.hom = e.iso.hom ≫ d.iso.hom := rfl

set_option maxHeartbeats 900000 in
-- The comparison reduces the two iterated scheme pullbacks and their functorial maps.
/-- The comparison uses the given transport on the original total scheme. -/
theorem stableMarkedCechComparison_total {V : Scheme.{0}} (w : V ⟶ R) :
    let x := pullback.fst p (w ≫ f)
    let v := pullback.snd p (w ≫ f)
    ∃ hx : x ≫ p = (v ≫ w) ≫ f,
      (stableMarkedCechComparison u F a w).hom.iso.hom ≫ pullback.fst p (w ≫ b) =
        stableMarkedCechTransport u F a (v ≫ w) x hx := by
  dsimp only
  let x := pullback.fst p (w ≫ f)
  let v := pullback.snd p (w ≫ f)
  have hx : x ≫ p = (v ≫ w) ≫ f := by
    rw [Category.assoc]
    exact pullback.condition
  refine ⟨hx, ?_⟩
  let e := iteratedPullbackIso p f w
  let d := iteratedPullbackIso p b w
  have he₁ : e.inv ≫ pullback.fst (pullback.snd p f) w ≫ pullback.fst p f = x := by
    rw [← iteratedPullbackIso_fst p f w]
    exact e.inv_hom_id_assoc _
  have he₂ : e.inv ≫ pullback.fst (pullback.snd p f) w ≫ pullback.snd p f = v ≫ w := by
    rw [pullback.condition, ← Category.assoc, ← iteratedPullbackIso_snd p f w]
    simp only [e, v, Iso.inv_hom_id_assoc]
  have he : e.inv ≫ pullback.fst (pullback.snd p f) w = pullback.lift x (v ≫ w) hx := by
    apply pullback.hom_ext
    · rw [Category.assoc, he₁, pullback.lift_fst]
    · rw [Category.assoc, he₂, pullback.lift_snd]
  have hd : d.hom ≫ pullback.fst p (w ≫ b) =
      pullback.fst (pullback.snd p b) w ≫ pullback.fst p b := iteratedPullbackIso_fst p b w
  have hm : ((cartesianStableFamilyFunctor w).map a.hom).iso.hom ≫
      pullback.fst (pullback.snd p b) w =
        pullback.fst (pullback.snd p f) w ≫ a.hom.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst a.hom w _ _
  unfold stableMarkedCechComparison
  simp only [Iso.trans_hom, stableMap_comp_total, Functor.mapIso_hom, Category.assoc]
  change e.inv ≫ ((cartesianStableFamilyFunctor w).map a.hom).iso.hom ≫
      d.hom ≫ pullback.fst p (w ≫ b) = _
  rw [hd, ← Category.assoc ((cartesianStableFamilyFunctor w).map a.hom).iso.hom, hm]
  rw [Category.assoc (pullback.fst (pullback.snd p f) w), ← Category.assoc e.inv, he]
  rfl

/-- Forward compatibility of the actual isomorphisms already forces
compatibility of the inverse maps on the target's actual overlap. -/
private theorem markedOpenInverse_agrees {B C D : Scheme.{0}} (𝒰 : B.OpenCover)
    (p₀ : C ⟶ B) (p₁ : D ⟶ B) (m₀ : Fin n → (B ⟶ C)) (m₁ : Fin n → (B ⟶ D))
    (hm₀ : ∀ k, m₀ k ≫ p₀ = 𝟙 B) (hm₁ : ∀ k, m₁ k ≫ p₁ = 𝟙 B)
    (A : ∀ i, MarkedFamilyIso (pullback.snd p₀ (𝒰.f i)) (pullback.snd p₁ (𝒰.f i))
      (cartesianMarks p₀ (𝒰.f i) m₀ hm₀) (cartesianMarks p₁ (𝒰.f i) m₁ hm₁))
    (hA : ∀ i j, pullback.fst (pullback.fst p₀ (𝒰.f i)) (pullback.fst p₀ (𝒰.f j)) ≫
        (A i).iso.hom ≫ pullback.fst p₁ (𝒰.f i) =
      pullback.snd (pullback.fst p₀ (𝒰.f i)) (pullback.fst p₀ (𝒰.f j)) ≫
        (A j).iso.hom ≫ pullback.fst p₁ (𝒰.f j)) (i j : 𝒰.I₀) :
    pullback.fst (pullback.fst p₁ (𝒰.f i)) (pullback.fst p₁ (𝒰.f j)) ≫
        (A i).iso.inv ≫ pullback.fst p₀ (𝒰.f i) =
      pullback.snd (pullback.fst p₁ (𝒰.f i)) (pullback.fst p₁ (𝒰.f j)) ≫
        (A j).iso.inv ≫ pullback.fst p₀ (𝒰.f j) := by
  let xi := pullback.fst p₀ (𝒰.f i)
  let xj := pullback.fst p₀ (𝒰.f j)
  let yi := pullback.fst p₁ (𝒰.f i)
  let yj := pullback.fst p₁ (𝒰.f j)
  let l := pullback.fst yi yj
  let r := pullback.snd yi yj
  let v := l ≫ (A i).iso.inv
  have hv : v ≫ pullback.snd p₀ (𝒰.f i) = l ≫ pullback.snd p₁ (𝒰.f i) := by
    have h : (A i).iso.inv ≫ pullback.snd p₀ (𝒰.f i) = pullback.snd p₁ (𝒰.f i) := by
      calc
        _ = (A i).iso.inv ≫ (A i).iso.hom ≫ pullback.snd p₁ (𝒰.f i) :=
          congrArg ((A i).iso.inv ≫ ·) (A i).hom_over.symm
        _ = _ := Iso.inv_hom_id_assoc _ _
    simp only [v, Category.assoc, h]
  have hvj : (v ≫ xi) ≫ p₀ = (r ≫ pullback.snd p₁ (𝒰.f j)) ≫ 𝒰.f j := by
    calc
      _ = (v ≫ pullback.snd p₀ (𝒰.f i)) ≫ 𝒰.f i := by
        simp only [xi, Category.assoc, pullback.condition]
      _ = (l ≫ pullback.snd p₁ (𝒰.f i)) ≫ 𝒰.f i := by rw [hv]
      _ = (l ≫ yi) ≫ p₁ := by simp only [yi, Category.assoc, pullback.condition]
      _ = (r ≫ yj) ≫ p₁ := by rw [show l ≫ yi = r ≫ yj from pullback.condition]
      _ = _ := by simp only [yj, Category.assoc, pullback.condition]
  let e : pullback yi yj ⟶ pullback p₀ (𝒰.f j) :=
    pullback.lift (v ≫ xi) (r ≫ pullback.snd p₁ (𝒰.f j)) hvj
  have he : e ≫ xj = v ≫ xi := pullback.lift_fst _ _ _
  let z : pullback yi yj ⟶ pullback xi xj := pullback.lift v e he.symm
  have hz₀ : z ≫ pullback.fst xi xj = v := pullback.lift_fst _ _ _
  have hz₁ : z ≫ pullback.snd xi xj = e := pullback.lift_snd _ _ _
  have hE : e ≫ (A j).iso.hom = r := by
    apply pullback.hom_ext
    · have hEq := congrArg (z ≫ ·) (hA i j)
      change z ≫ pullback.fst xi xj ≫ (A i).iso.hom ≫ yi =
        z ≫ pullback.snd xi xj ≫ (A j).iso.hom ≫ yj at hEq
      rw [← Category.assoc z (pullback.fst xi xj), hz₀,
        ← Category.assoc z (pullback.snd xi xj), hz₁] at hEq
      change (e ≫ (A j).iso.hom) ≫ yj = r ≫ yj
      rw [Category.assoc, ← hEq, show v = l ≫ (A i).iso.inv from rfl, Category.assoc,
        Iso.inv_hom_id_assoc, pullback.condition]
    · rw [Category.assoc, (A j).hom_over]
      exact pullback.lift_snd _ _ _
  have hE' : e = r ≫ (A j).iso.inv := by
    rw [← hE, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact he.symm.trans (congrArg (· ≫ xj) hE') |>.trans (Category.assoc _ _ _)

private theorem cartesianEqIso_fst {B C : Scheme.{0}} (E : StableMarkedCurveFamily C g n)
    {k k' : B ⟶ C} (e : k = k') :
    (eqToIso (congrArg (cartesianStableFamily E) e)).hom.iso.hom ≫
        pullback.fst E.prestable.projection k' = pullback.fst E.prestable.projection k := by
  subst k'
  exact Category.id_comp _

private def cechComparisonBetween {V : Scheme.{0}} (w : V ⟶ R) {j₀ j₁ : V ⟶ T}
    (h₀ : w ≫ f = j₀) (h₁ : w ≫ b = j₁) :
    cartesianStableFamily F j₀ ≅ cartesianStableFamily F j₁ :=
  eqToIso (congrArg (cartesianStableFamily F) h₀.symm) ≪≫
    stableMarkedCechComparison u F a w ≪≫
    eqToIso (congrArg (cartesianStableFamily F) h₁)

private theorem cechComparisonBetween_total {V : Scheme.{0}} (w : V ⟶ R) {j₀ j₁ : V ⟶ T}
    (h₀ : w ≫ f = j₀) (h₁ : w ≫ b = j₁) :
    let x := pullback.fst p j₀
    let v := pullback.snd p j₀
    ∃ hx : x ≫ p = (v ≫ w) ≫ f,
      (cechComparisonBetween u F a w h₀ h₁).hom.iso.hom ≫ pullback.fst p j₁ =
        stableMarkedCechTransport u F a (v ≫ w) x hx := by
  subst j₀
  subst j₁
  obtain ⟨hx, h⟩ := stableMarkedCechComparison_total u F a w
  refine ⟨hx, ?_⟩
  unfold cechComparisonBetween
  rw [Iso.trans_hom, Iso.trans_hom, stableMap_comp_total, stableMap_comp_total]
  simp only [eqToIso_refl, Category.assoc]
  exact h

variable (𝒰 : S.OpenCover.{0}) (s : ∀ i, 𝒰.X i ⟶ T) (hs : ∀ i, s i ≫ u = 𝒰.f i)
  (h : StableMarkedCechCocycle u F a)

private abbrev recoveryCover : T.OpenCover := 𝒰.pullback₁ u
private abbrev recoverSource (i : 𝒰.I₀) : (recoveryCover u 𝒰).X i ⟶ T :=
  (recoveryCover u 𝒰).f i
private abbrev recoverBase (i : 𝒰.I₀) : (recoveryCover u 𝒰).X i ⟶ 𝒰.X i :=
  𝒰.pullbackHom u i

private abbrev recoveryCoverChart (i : 𝒰.I₀) := (recoveryCover u 𝒰).X i
private abbrev recoveryProjection :=
  (locallySplitStableMarkedFamily u F a 𝒰 s hs h).prestable.projection
private abbrev recoveryChartProjection (i : 𝒰.I₀) :=
  (cartesianStableFamily F (s i)).prestable.projection
private abbrev recoveryChartIntoG (i : 𝒰.I₀) :=
  (locallySplitStableMarkedFamily_iso u F a 𝒰 s hs h i).hom.iso.hom ≫
    pullback.fst (recoveryProjection u F a 𝒰 s hs h) (𝒰.f i)

local notation "W" => recoveryCoverChart u 𝒰
local notation "j₀" => recoverSource u 𝒰
local notation "k" => recoverBase u 𝒰
local notation "G" => locallySplitStableMarkedFamily u F a 𝒰 s hs h
local notation "Q" => recoveryProjection u F a 𝒰 s hs h
local notation "α" => recoveryChartProjection F 𝒰 s
local notation "β" => recoveryChartIntoG u F a 𝒰 s hs h

@[reassoc]
private theorem recoveryBaseSquare (i : 𝒰.I₀) : j₀ i ≫ u = k i ≫ 𝒰.f i :=
  pullback.condition

private def recoveryPair (i : 𝒰.I₀) : W i ⟶ R :=
  pullback.lift (j₀ i) (k i ≫ s i) (by rw [Category.assoc, hs, recoveryBaseSquare])

@[reassoc, simp]
private theorem recoveryPair_fst (i : 𝒰.I₀) : recoveryPair u 𝒰 s hs i ≫ f = j₀ i :=
  pullback.lift_fst _ _ _

@[reassoc, simp]
private theorem recoveryPair_snd (i : 𝒰.I₀) : recoveryPair u 𝒰 s hs i ≫ b = k i ≫ s i :=
  pullback.lift_snd _ _ _

private def recoveryChartCechIso (i : 𝒰.I₀) :
    cartesianStableFamily F (j₀ i) ≅ cartesianStableFamily F (k i ≫ s i) :=
  cechComparisonBetween u F a (recoveryPair u 𝒰 s hs i)
    (recoveryPair_fst u 𝒰 s hs i) (recoveryPair_snd u 𝒰 s hs i)

private def recoveryChartLocalIso (i : 𝒰.I₀) :
    cartesianStableFamily F (j₀ i) ≅
      cartesianStableFamily (cartesianStableFamily F (s i)) (k i) :=
  recoveryChartCechIso u F a 𝒰 s hs i ≪≫
    ((cartesianStableFamilyComposition (s i) (k i)).app F).symm

private def recoveryChartToLocal (i : 𝒰.I₀) :
    pullback p (j₀ i) ⟶ (cartesianStableFamily F (s i)).prestable.curve :=
  (recoveryChartLocalIso u F a 𝒰 s hs i).hom.iso.hom ≫ pullback.fst (α i) (k i)

@[reassoc]
private theorem recoveryChartToLocal_over (i : 𝒰.I₀) :
    recoveryChartToLocal u F a 𝒰 s hs i ≫ (α i) = pullback.snd p (j₀ i) ≫ k i := by
  unfold recoveryChartToLocal
  have h₁ : (recoveryChartLocalIso u F a 𝒰 s hs i).hom.iso.hom ≫ pullback.snd (α i) (k i) =
      pullback.snd p (j₀ i) := (recoveryChartLocalIso u F a 𝒰 s hs i).hom.hom_over
  rw [Category.assoc, pullback.condition, ← Category.assoc, h₁]

private theorem recoveryChartToLocal_total (i : 𝒰.I₀) :
    let x := pullback.fst p (j₀ i)
    let z := pullback.snd p (j₀ i)
    let w := recoveryPair u 𝒰 s hs i
    ∃ hx : x ≫ p = (z ≫ w) ≫ f,
      recoveryChartToLocal u F a 𝒰 s hs i ≫ pullback.fst p (s i) =
        stableMarkedCechTransport u F a (z ≫ w) x hx := by
  dsimp only
  let e := iteratedPullbackIso p (s i) (k i)
  have he : e.inv ≫ pullback.fst (pullback.snd p (s i)) (k i) ≫ pullback.fst p (s i) =
      pullback.fst p (k i ≫ s i) := by
    rw [← iteratedPullbackIso_fst p (s i) (k i)]
    exact e.inv_hom_id_assoc _
  obtain ⟨hx, heq⟩ := cechComparisonBetween_total u F a (recoveryPair u 𝒰 s hs i)
    (recoveryPair_fst u 𝒰 s hs i) (recoveryPair_snd u 𝒰 s hs i)
  refine ⟨hx, ?_⟩
  unfold recoveryChartToLocal recoveryChartLocalIso
  rw [Iso.trans_hom, stableMap_comp_total, Category.assoc, Category.assoc]
  change (recoveryChartCechIso u F a 𝒰 s hs i).hom.iso.hom ≫
      e.inv ≫ pullback.fst (pullback.snd p (s i)) (k i) ≫ pullback.fst p (s i) = _
  rw [he]
  exact heq

private def recoveryChartIso (i : 𝒰.I₀) : cartesianStableFamily F (j₀ i) ≅
    cartesianStableFamily (cartesianStableFamily (G) u) (j₀ i) :=
  recoveryChartLocalIso u F a 𝒰 s hs i ≪≫
    (cartesianStableFamilyFunctor (k i)).mapIso
      (locallySplitStableMarkedFamily_iso u F a 𝒰 s hs h i) ≪≫
    (cartesianStableFamilyComposition (𝒰.f i) (k i)).app (G) ≪≫
    eqToIso (congrArg (cartesianStableFamily (G)) (recoveryBaseSquare u 𝒰 i).symm) ≪≫
    ((cartesianStableFamilyComposition u (j₀ i)).app (G)).symm

set_option maxHeartbeats 1000000 in
-- The chart comparison computes four Cartesian reindexings on the same total scheme.
private theorem recoveryChartIso_total (i : 𝒰.I₀) :
    (recoveryChartIso u F a 𝒰 s hs h i).hom.iso.hom ≫
        pullback.fst (pullback.snd (Q) u) (j₀ i) ≫ pullback.fst (Q) u =
      recoveryChartToLocal u F a 𝒰 s hs i ≫ (β) i := by
  let E := (G)
  let q := (Q)
  let d := locallySplitStableMarkedFamily_iso u F a 𝒰 s hs h i
  let e := iteratedPullbackIso q u (j₀ i)
  have he : e.inv ≫ pullback.fst (pullback.snd q u) (j₀ i) ≫ pullback.fst q u =
      pullback.fst q (j₀ i ≫ u) := by
    rw [← iteratedPullbackIso_fst q u (j₀ i)]
    exact e.inv_hom_id_assoc _
  have h₁ : ((cartesianStableFamilyFunctor (k i)).map d.hom).iso.hom ≫
        pullback.fst (pullback.snd q (𝒰.f i)) (k i) =
      pullback.fst (α i) (k i) ≫ d.hom.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst d.hom (k i)
    (cartesianStableFamily F (s i)).prestable.section_eq
    (cartesianStableFamily E (𝒰.f i)).prestable.section_eq
  have h₂ := cartesianEqIso_fst E (recoveryBaseSquare u 𝒰 i).symm
  unfold recoveryChartIso recoveryChartToLocal
  simp only [Iso.trans_hom, stableMap_comp_total, Functor.mapIso_hom, Category.assoc]
  change (recoveryChartLocalIso u F a 𝒰 s hs i).hom.iso.hom ≫
      ((cartesianStableFamilyFunctor (k i)).map d.hom).iso.hom ≫
      (iteratedPullbackIso q (𝒰.f i) (k i)).hom ≫
      (eqToIso (congrArg (cartesianStableFamily E)
        (recoveryBaseSquare u 𝒰 i).symm)).hom.iso.hom ≫
      e.inv ≫ pullback.fst (pullback.snd q u) (j₀ i) ≫ pullback.fst q u =
    (recoveryChartLocalIso u F a 𝒰 s hs i).hom.iso.hom ≫ pullback.fst (α i) (k i) ≫
      d.hom.iso.hom ≫ pullback.fst q (𝒰.f i)
  rw [he, h₂, iteratedPullbackIso_fst,
    ← Category.assoc ((cartesianStableFamilyFunctor (k i)).map d.hom).iso.hom, h₁,
    Category.assoc (pullback.fst (α i) (k i))]

private theorem recoveryChartToLocal_onPoint {V : Scheme.{0}} (i : 𝒰.I₀)
    (v : V ⟶ pullback p (j₀ i)) :
    let w := v ≫ pullback.snd p (j₀ i) ≫ recoveryPair u 𝒰 s hs i
    let z := v ≫ pullback.fst p (j₀ i)
    ∃ hz : z ≫ p = w ≫ f,
      v ≫ recoveryChartToLocal u F a 𝒰 s hs i ≫ pullback.fst p (s i) =
        stableMarkedCechTransport u F a w z hz := by
  obtain ⟨hx, hL⟩ := recoveryChartToLocal_total u F a 𝒰 s hs i
  dsimp only at hx hL ⊢
  have hv : (v ≫ pullback.fst p (j₀ i)) ≫ p =
      (v ≫ pullback.snd p (j₀ i) ≫ recoveryPair u 𝒰 s hs i) ≫ f := by
    simpa only [Category.assoc] using congrArg (v ≫ ·) hx
  refine ⟨hv, ?_⟩
  simp only [hL, stableMarkedCechTransport_precomp]

set_option maxHeartbeats 1600000 in
-- Compatibility reduces several actual chart restrictions and their pullback projections.
private theorem recoveryChartIso_forward_agrees (i j : 𝒰.I₀) :
    pullback.fst (pullback.fst p (j₀ i)) (pullback.fst p (j₀ j)) ≫
        (recoveryChartIso u F a 𝒰 s hs h i).hom.iso.hom ≫
        pullback.fst (pullback.snd (Q) u) (j₀ i) =
      pullback.snd (pullback.fst p (j₀ i)) (pullback.fst p (j₀ j)) ≫
        (recoveryChartIso u F a 𝒰 s hs h j).hom.iso.hom ≫
        pullback.fst (pullback.snd (Q) u) (j₀ j) := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, recoveryChartIso_total, Category.assoc, Category.assoc,
      recoveryChartIso_total]
    let xi := pullback.fst p (j₀ i)
    let xj := pullback.fst p (j₀ j)
    let A := pullback xi xj
    let m₀ : A ⟶ pullback p (j₀ i) := pullback.fst xi xj
    let m₁ : A ⟶ pullback p (j₀ j) := pullback.snd xi xj
    let z : A ⟶ X := m₀ ≫ xi
    have hz : m₁ ≫ xj = z := (show m₀ ≫ xi = m₁ ≫ xj from pullback.condition).symm
    let y₀ := m₀ ≫ pullback.snd p (j₀ i) ≫ k i
    let y₁ := m₁ ≫ pullback.snd p (j₀ j) ≫ k j
    let c₀ := m₀ ≫ recoveryChartToLocal u F a 𝒰 s hs i
    let c₁ := m₁ ≫ recoveryChartToLocal u F a 𝒰 s hs j
    have hc₀ : c₀ ≫ (α i) = y₀ := by
      simp only [c₀, y₀, Category.assoc, recoveryChartToLocal_over]
    have hc₁ : c₁ ≫ (α j) = y₁ := by
      simp only [c₁, y₁, Category.assoc, recoveryChartToLocal_over]
    have hY (i₀ : 𝒰.I₀) (m : A ⟶ pullback p (j₀ i₀)) :
        (m ≫ pullback.snd p (j₀ i₀) ≫ k i₀) ≫ 𝒰.f i₀ =
          (m ≫ pullback.fst p (j₀ i₀)) ≫ p ≫ u := by
      have H : pullback.fst p (j₀ i₀) ≫ p = pullback.snd p (j₀ i₀) ≫ j₀ i₀ :=
        pullback.condition
      calc
        _ = (m ≫ (pullback.snd p (j₀ i₀) ≫ j₀ i₀)) ≫ u := by
          simp only [Category.assoc, recoveryBaseSquare u 𝒰 i₀]
        _ = _ := by rw [← H, ← Category.assoc m, Category.assoc]
    have hy₀ : y₀ ≫ 𝒰.f i = z ≫ p ≫ u := hY i m₀
    have hy₁ : y₁ ≫ 𝒰.f j = z ≫ p ≫ u := by
      have he : y₁ ≫ 𝒰.f j = (m₁ ≫ xj) ≫ p ≫ u := hY j m₁
      rw [hz] at he
      exact he
    let w₀ := m₀ ≫ pullback.snd p (j₀ i) ≫ recoveryPair u 𝒰 s hs i
    let w₁ := m₁ ≫ pullback.snd p (j₀ j) ≫ recoveryPair u 𝒰 s hs j
    obtain ⟨h₀, eq₀⟩ := recoveryChartToLocal_onPoint u F a 𝒰 s hs i m₀
    obtain ⟨h₁, eq₁⟩ := recoveryChartToLocal_onPoint u F a 𝒰 s hs j m₁
    have h₀' : z ≫ p = w₀ ≫ f := h₀
    have h₁' : z ≫ p = w₁ ≫ f :=
      (congrArg (· ≫ p) hz.symm).trans h₁
    have eq₀' : c₀ ≫ pullback.fst p (s i) = stableMarkedCechTransport u F a w₀ z h₀' := by
      simpa only [c₀, Category.assoc] using eq₀
    have eq₁' : c₁ ≫ pullback.fst p (s j) = stableMarkedCechTransport u F a w₁ z h₁' := by
      have hEq : c₁ ≫ pullback.fst p (s j) =
          stableMarkedCechTransport u F a w₁ (m₁ ≫ xj) h₁ :=
        (Category.assoc _ _ _).trans eq₁
      simpa only [hz] using hEq
    let w : A ⟶ R := pullback.lift (y₀ ≫ s i) (y₁ ≫ s j) (by
      calc
        _ = y₀ ≫ 𝒰.f i := by rw [Category.assoc y₀, hs i]
        _ = y₁ ≫ 𝒰.f j := hy₀.trans hy₁.symm
        _ = _ := by rw [Category.assoc y₁, hs j])
    have hw₀ : w ≫ f = y₀ ≫ s i := pullback.lift_fst _ _ _
    have hw₁ : w ≫ b = y₁ ≫ s j := pullback.lift_snd _ _ _
    have hp₀ : w₀ ≫ b = w ≫ f := by
      simp only [w₀, hw₀, y₀, Category.assoc, recoveryPair_snd]
    have hp₁ : w ≫ b = w₁ ≫ b := by
      simp only [w₁, hw₁, y₁, Category.assoc, recoveryPair_snd]
    let v : A ⟶ chartOverlap 𝒰 (α) i j := pullback.lift c₀ y₁ (by
      rw [← Category.assoc, hc₀, hy₀, hy₁])
    let t := locallySplitCartesianTransitions u F a 𝒰 s hs h
    let l := chartOverlapFst 𝒰 (α)
    let r := chartOverlapSnd 𝒰 (α)
    have hv₀ : v ≫ l i j = c₀ := pullback.lift_fst _ _ _
    have hv₁ : v ≫ r i j = y₁ := pullback.lift_snd _ _ _
    have hw₀' : w ≫ f = v ≫ l i j ≫ (α i) ≫ s i := by
      rw [hw₀, ← Category.assoc v, hv₀, ← Category.assoc c₀, hc₀]
    have hw₁' : w ≫ b = v ≫ r i j ≫ s j := by rw [hw₁, ← Category.assoc v, hv₁]
    obtain ⟨hV, eV⟩ :=
      locallySplitCartesianTransitions_point u F a 𝒰 s hs h i j v w hw₀' hw₁'
    have hSource : v ≫ l i j ≫ pullback.fst p (s i) =
        stableMarkedCechTransport u F a w₀ z h₀' := by
      rw [← Category.assoc, hv₀, eq₀']
    have hTarget : v ≫ t.map i j ≫ l j i = c₁ := by
      apply pullback.hom_ext
      · have hCycle := stableMarkedCechTransport_triangle u F a h w₀ w w₁ hp₀ hp₁
          (h₀'.symm.trans h₁') z h₀'
        change _ ≫ pullback.fst p (s j) = c₁ ≫ pullback.fst p (s j)
        rw [Category.assoc, Category.assoc, eV, eq₁']
        simpa only [← hSource] using hCycle
      · have hb : t.map i j ≫ l j i ≫ (α j) = r i j := t.right i j
        change (v ≫ t.map i j ≫ l j i) ≫ (α j) = c₁ ≫ (α j)
        rw [Category.assoc, Category.assoc, hb, hv₁, hc₁]
    have hG := congrArg (v ≫ ·) (locallySplitStableMarkedFamily_overlap u F a 𝒰 s hs h i j)
    change v ≫ l i j ≫ (β) i = v ≫ t.map i j ≫ l j i ≫ (β) j at hG
    have hT : (v ≫ t.map i j) ≫ l j i = c₁ := (Category.assoc _ _ _).trans hTarget
    rw [← Category.assoc v (l i j), hv₀, ← Category.assoc v (t.map i j),
      ← Category.assoc (v ≫ t.map i j), hT] at hG
    simpa only [c₀, c₁, Category.assoc] using hG
  · have hOver (i₀ : 𝒰.I₀) : (recoveryChartIso u F a 𝒰 s hs h i₀).hom.iso.hom ≫
        pullback.snd (pullback.snd (Q) u) (j₀ i₀) = pullback.snd p (j₀ i₀) :=
      (recoveryChartIso u F a 𝒰 s hs h i₀).hom.hom_over
    have hAux (i₀ : 𝒰.I₀) : (recoveryChartIso u F a 𝒰 s hs h i₀).hom.iso.hom ≫
        pullback.fst (pullback.snd (Q) u) (j₀ i₀) ≫ pullback.snd (Q) u =
          pullback.fst p (j₀ i₀) ≫ p := by
      rw [pullback.condition, ← Category.assoc, hOver, ← pullback.condition]
    simpa only [Category.assoc, hAux] using
      (show pullback.fst (pullback.fst p (j₀ i)) (pullback.fst p (j₀ j)) ≫
          pullback.fst p (j₀ i) ≫ p =
        pullback.snd (pullback.fst p (j₀ i)) (pullback.fst p (j₀ j)) ≫
          pullback.fst p (j₀ j) ≫ p from
        pullback.condition_assoc p)

private theorem recoveryIso_exists :
    ∃ e : F ⟶ cartesianStableFamily (G) u,
      ∀ i : 𝒰.I₀, (cartesianStableFamilyFunctor (j₀ i)).map e =
        (recoveryChartIso u F a 𝒰 s hs h i).hom := by
  let Y := cartesianStableFamily (G) u
  let B (i : 𝒰.I₀) := (recoveryChartIso u F a 𝒰 s hs h i).hom
  have hB := recoveryChartIso_forward_agrees u F a 𝒰 s hs h
  have hBi := markedOpenInverse_agrees (recoveryCover u 𝒰) p Y.prestable.projection
    F.prestable.marks Y.prestable.marks F.prestable.section_eq Y.prestable.section_eq B hB
  obtain ⟨e, he, _⟩ :=
    markedFamilyIso_glue_openCover (recoveryCover u 𝒰) p Y.prestable.projection
      F.prestable.marks Y.prestable.marks F.prestable.section_eq Y.prestable.section_eq B hB hBi
  exact ⟨e, he⟩

/-- The actual family glued over the original base recovers the given
stable marked family after pulling back to the original cover. -/
def locallySplitStableMarkedFamily_recovery : F ≅ cartesianStableFamily (G) u :=
  asIso (Classical.choose (recoveryIso_exists u F a 𝒰 s hs h))

private theorem locallySplitRecovery_on_chart (i : 𝒰.I₀) :
    pullback.fst p (j₀ i) ≫
        (locallySplitStableMarkedFamily_recovery u F a 𝒰 s hs h).hom.iso.hom ≫
          pullback.fst (Q) u =
      recoveryChartToLocal u F a 𝒰 s hs i ≫ (β) i := by
  have he := Classical.choose_spec (recoveryIso_exists u F a 𝒰 s hs h) i
  change (cartesianStableFamilyFunctor (j₀ i)).map
      (locallySplitStableMarkedFamily_recovery u F a 𝒰 s hs h).hom = _ at he
  rw [← recoveryChartIso_total u F a 𝒰 s hs h i, ← he]
  let e := (locallySplitStableMarkedFamily_recovery u F a 𝒰 s hs h).hom
  have hc : ((cartesianStableFamilyFunctor (j₀ i)).map e).iso.hom ≫
        pullback.fst (pullback.snd (Q) u) (j₀ i) = pullback.fst p (j₀ i) ≫ e.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst e (j₀ i) F.prestable.section_eq
      (cartesianStableFamily (G) u).prestable.section_eq
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst (Q) u) hc.symm).trans
    (Category.assoc _ _ _))

private theorem locallySplitRecovery_evaluate {V : Scheme.{0}} (i : 𝒰.I₀)
    (v : V ⟶ 𝒰.X i) (z : V ⟶ X) (w : V ⟶ R)
    (hv : (z ≫ p) ≫ u = v ≫ 𝒰.f i)
    (hw₀ : w ≫ f = z ≫ p) (hw₁ : w ≫ b = v ≫ s i) :
    ∃ y : V ⟶ (cartesianStableFamily F (s i)).prestable.curve,
      y ≫ (α i) = v ∧
      y ≫ pullback.fst p (s i) = stableMarkedCechTransport u F a w z hw₀.symm ∧
      y ≫ (β) i = z ≫
        (locallySplitStableMarkedFamily_recovery u F a 𝒰 s hs h).hom.iso.hom ≫
          pullback.fst (Q) u := by
  let c : V ⟶ W i := pullback.lift (z ≫ p) v hv
  have hc₀ : c ≫ j₀ i = z ≫ p := pullback.lift_fst _ _ _
  have hc₁ : c ≫ k i = v := pullback.lift_snd _ _ _
  let m : V ⟶ pullback p (j₀ i) := pullback.lift z c hc₀.symm
  have hm₀ : m ≫ pullback.fst p (j₀ i) = z := pullback.lift_fst _ _ _
  have hm₁ : m ≫ pullback.snd p (j₀ i) = c := pullback.lift_snd _ _ _
  have hmW : m ≫ pullback.snd p (j₀ i) ≫ recoveryPair u 𝒰 s hs i = w := by
    rw [← Category.assoc, hm₁]
    apply pullback.hom_ext
    · rw [Category.assoc, recoveryPair_fst, hc₀, hw₀]
    · rw [Category.assoc, recoveryPair_snd, ← Category.assoc c, hc₁, hw₁]
  let y := m ≫ recoveryChartToLocal u F a 𝒰 s hs i
  have hY : y ≫ (α i) = v := by
    change (m ≫ recoveryChartToLocal u F a 𝒰 s hs i) ≫ (α i) = v
    rw [Category.assoc, recoveryChartToLocal_over, ← Category.assoc m, hm₁, hc₁]
  refine ⟨y, hY, ?_, ?_⟩
  · obtain ⟨hy, H⟩ := recoveryChartToLocal_onPoint u F a 𝒰 s hs i m
    have he : y ≫ pullback.fst p (s i) = stableMarkedCechTransport u F a
        (m ≫ pullback.snd p (j₀ i) ≫ recoveryPair u 𝒰 s hs i)
        (m ≫ pullback.fst p (j₀ i)) hy :=
      (Category.assoc _ _ _).trans H
    simpa only [hmW, hm₀] using he
  · have H := congrArg (m ≫ ·) (locallySplitRecovery_on_chart u F a 𝒰 s hs h i)
    change m ≫ pullback.fst p (j₀ i) ≫
        (locallySplitStableMarkedFamily_recovery u F a 𝒰 s hs h).hom.iso.hom ≫
          pullback.fst (Q) u = m ≫ recoveryChartToLocal u F a 𝒰 s hs i ≫ (β) i at H
    rw [← Category.assoc m (pullback.fst p (j₀ i)), hm₀,
      ← Category.assoc m (recoveryChartToLocal u F a 𝒰 s hs i)] at H
    exact H.symm

private theorem locallySplitRecovery_respects_transport_on_chart {V : Scheme.{0}} (i : 𝒰.I₀)
    (v : V ⟶ 𝒰.X i) (w : V ⟶ R) (x₀ : V ⟶ X) (hx₀ : x₀ ≫ p = w ≫ f)
    (hv : (x₀ ≫ p) ≫ u = v ≫ 𝒰.f i) :
    let x₁ := stableMarkedCechTransport u F a w x₀ hx₀
    let e := (locallySplitStableMarkedFamily_recovery u F a 𝒰 s hs h).hom.iso.hom
    x₀ ≫ e ≫ pullback.fst (Q) u = x₁ ≫ e ≫ pullback.fst (Q) u := by
  let x₁ := stableMarkedCechTransport u F a w x₀ hx₀
  have hx₁ : x₁ ≫ p = w ≫ b := stableMarkedCechTransport_over u F a w x₀ hx₀
  have hBase : (x₀ ≫ p) ≫ u = (x₁ ≫ p) ≫ u := by
    simp only [hx₀, hx₁, Category.assoc, pullback.condition]
  have hv' : (x₁ ≫ p) ≫ u = v ≫ 𝒰.f i := hBase.symm.trans hv
  let w₀ : V ⟶ R := pullback.lift (x₀ ≫ p) (v ≫ s i) (by
    rw [Category.assoc v, hs i, hv])
  let w₁ : V ⟶ R := pullback.lift (x₁ ≫ p) (v ≫ s i) (by
    rw [Category.assoc v, hs i, hv'])
  have h₀f : w₀ ≫ f = x₀ ≫ p := pullback.lift_fst _ _ _
  have h₀b : w₀ ≫ b = v ≫ s i := pullback.lift_snd _ _ _
  have h₁f : w₁ ≫ f = x₁ ≫ p := pullback.lift_fst _ _ _
  have h₁b : w₁ ≫ b = v ≫ s i := pullback.lift_snd _ _ _
  obtain ⟨y₀, hy₀, hy₀X, hy₀G⟩ :=
    locallySplitRecovery_evaluate u F a 𝒰 s hs h i v x₀ w₀ hv h₀f h₀b
  obtain ⟨y₁, hy₁, hy₁X, hy₁G⟩ :=
    locallySplitRecovery_evaluate u F a 𝒰 s hs h i v x₁ w₁ hv' h₁f h₁b
  have he : y₁ = y₀ := by
    apply pullback.hom_ext
    · rw [hy₁X, hy₀X]
      exact stableMarkedCechTransport_triangle u F a h w w₁ w₀ (hx₁.symm.trans h₁f.symm)
        (h₁b.trans h₀b.symm) (hx₀.symm.trans h₀f.symm) x₀ hx₀
    · change y₁ ≫ (α i) = y₀ ≫ (α i)
      rw [hy₀, hy₁]
  dsimp only
  rw [← hy₀G, ← hy₁G, he]

private theorem locallySplitRecoveryCech_total :
    let e := (locallySplitStableMarkedFamily_recovery u F a 𝒰 s hs h).hom.iso.hom
    pullback.fst p f ≫ e ≫ pullback.fst (Q) u =
      a.hom.iso.hom ≫ pullback.fst p b ≫ e ≫ pullback.fst (Q) u := by
  dsimp only
  let Z := pullback p f
  let z : Z ⟶ R := pullback.snd p f
  let x : Z ⟶ X := pullback.fst p f
  let 𝒱 : Z.OpenCover := 𝒰.pullback₁ ((z ≫ f) ≫ u)
  apply 𝒱.hom_ext
  intro i
  let b₀ := 𝒱.f i
  let j := 𝒰.pullbackHom ((z ≫ f) ≫ u) i
  have hj : b₀ ≫ (z ≫ f) ≫ u = j ≫ 𝒰.f i := by
    rw [← Category.assoc b₀ (z ≫ f)]
    exact (Category.assoc _ _ _).trans pullback.condition
  have hx : x ≫ p = z ≫ f := pullback.condition
  have hx' : (b₀ ≫ x) ≫ p = (b₀ ≫ z) ≫ f := by
    simp only [Category.assoc, hx]
  have hv : ((b₀ ≫ x) ≫ p) ≫ u = j ≫ 𝒰.f i := by
    simpa only [Category.assoc, hx] using hj
  have hm : pullback.lift (b₀ ≫ x) (b₀ ≫ z) hx' = b₀ := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  have hTransport : stableMarkedCechTransport u F a (b₀ ≫ z) (b₀ ≫ x) hx' =
      b₀ ≫ a.hom.iso.hom ≫ pullback.fst p b := by
    rw [stableMarkedCechTransport, hm]
  have H := locallySplitRecovery_respects_transport_on_chart u F a 𝒰 s hs h i j
    (b₀ ≫ z) (b₀ ≫ x) hx' hv
  dsimp only at H
  simpa only [hTransport, Category.assoc] using H

set_option maxHeartbeats 1700000 in
-- The categorical equality reduces the two iterated total schemes and their base maps.
/-- Pullback of the recovery map identifies the original Čech transition
with the canonical transition of the descended family on the same overlap. -/
theorem locallySplitStableMarkedFamily_compatible :
    (cartesianStableFamilyFunctor f).mapIso
        (locallySplitStableMarkedFamily_recovery u F a 𝒰 s hs h) ≪≫
        stableMarkedCartesianCechTransition u (G) =
      a ≪≫ (cartesianStableFamilyFunctor b).mapIso
        (locallySplitStableMarkedFamily_recovery u F a 𝒰 s hs h) := by
  let q := (Q)
  let p' := pullback.snd q u
  let e := locallySplitStableMarkedFamily_recovery u F a 𝒰 s hs h
  let l := ((cartesianStableFamilyFunctor f).map e.hom).iso.hom
  let r := ((cartesianStableFamilyFunctor b).map e.hom).iso.hom
  let c := (stableMarkedCartesianCechTransition u (G)).hom.iso.hom
  have hl : l ≫ pullback.snd p' f = pullback.snd p f :=
    ((cartesianStableFamilyFunctor f).map e.hom).hom_over
  have hr : r ≫ pullback.snd p' b = pullback.snd p b :=
    ((cartesianStableFamilyFunctor b).map e.hom).hom_over
  have hc : c ≫ pullback.snd p' b = pullback.snd p' f :=
    (stableMarkedCartesianCechTransition u (G)).hom.hom_over
  have ha : a.hom.iso.hom ≫ pullback.snd p b = pullback.snd p f := a.hom.hom_over
  have hL : l ≫ pullback.fst p' f = pullback.fst p f ≫ e.hom.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst e.hom f _ _
  have hR : r ≫ pullback.fst p' b = pullback.fst p b ≫ e.hom.iso.hom :=
    MarkedFamilyIso.cartesian_hom_fst e.hom b _ _
  have hC : c ≫ pullback.fst p' b ≫ pullback.fst q u =
      pullback.fst p' f ≫ pullback.fst q u := stableMarkedCartesianCechTransition_total u (G)
  have hLX : l ≫ pullback.fst p' f ≫ pullback.fst q u =
      pullback.fst p f ≫ e.hom.iso.hom ≫ pullback.fst q u := by
    rw [← Category.assoc l, hL, Category.assoc]
  have hRX : r ≫ pullback.fst p' b ≫ pullback.fst q u =
      pullback.fst p b ≫ e.hom.iso.hom ≫ pullback.fst q u := by
    rw [← Category.assoc r, hR, Category.assoc]
  apply Iso.ext
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  change l ≫ c = a.hom.iso.hom ≫ r
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · change ((l ≫ c) ≫ pullback.fst p' b) ≫ pullback.fst q u =
        ((a.hom.iso.hom ≫ r) ≫ pullback.fst p' b) ≫ pullback.fst q u
      simpa only [Category.assoc, hC, hLX, hRX] using
        locallySplitRecoveryCech_total u F a 𝒰 s hs h
    · have hC' : c ≫ pullback.fst p' b ≫ p' = pullback.snd p' f ≫ b := by
        rw [pullback.condition, ← Category.assoc c, hc]
      have hR' : r ≫ pullback.fst p' b ≫ p' = pullback.snd p b ≫ b := by
        rw [pullback.condition, ← Category.assoc r, hr]
      change ((l ≫ c) ≫ pullback.fst p' b) ≫ p' =
        ((a.hom.iso.hom ≫ r) ≫ pullback.fst p' b) ≫ p'
      simp only [Category.assoc, hC', hR']
      rw [← Category.assoc l, hl, ← Category.assoc a.hom.iso.hom, ha]
  · change (l ≫ c) ≫ pullback.snd p' b = (a.hom.iso.hom ≫ r) ≫ pullback.snd p' b
    rw [Category.assoc, Category.assoc, hc, hl, hr, ha]

include 𝒰 s hs h in
/-- The original stable marked datum on a Zariski-locally split cover is
effective and recovers its given transition on the actual pair overlap. -/
theorem stableMarkedLocallySplitDescent_effective :
    ∃ (E : StableMarkedCurveFamily S g n) (e : F ≅ cartesianStableFamily E u),
      (cartesianStableFamilyFunctor f).mapIso e ≪≫ stableMarkedCartesianCechTransition u E =
        a ≪≫ (cartesianStableFamilyFunctor b).mapIso e :=
  ⟨(G), locallySplitStableMarkedFamily_recovery u F a 𝒰 s hs h,
    locallySplitStableMarkedFamily_compatible u F a 𝒰 s hs h⟩

end WP.AlgebraicGeometry.MarkedCurves
