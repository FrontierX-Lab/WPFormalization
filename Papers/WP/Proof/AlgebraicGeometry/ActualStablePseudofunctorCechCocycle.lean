import Papers.WP.Proof.AlgebraicGeometry.StableMarkedPseudofunctorDescentProjections
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedSplitDescent

/-! Passing from the actual pseudofunctor descent datum to its original marked Čech arrow. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T V : Scheme.{0}} {g n : ℕ} (u : T ⟶ S)
    (D : (stableMarkedFamilyPseudofunctor g n).DescentData (fun _ : Unit => u))

private abbrev F : StableMarkedCurveFamily T g n := D.obj ()

local notation "l" => pullback.fst u u
local notation "r" => pullback.snd u u
private abbrev q := (F u D).prestable.projection
local notation "p" => q u D
private abbrev curve := (F u D).prestable.curve
local notation "X" => curve u D

/-- The specified transition on the original scheme-theoretic overlap. -/
def actualStablePseudofunctorCechArrow :
    cartesianStableFamily (F u D) l ≅ cartesianStableFamily (F u D) r :=
  asIso (show cartesianStableFamily (F u D) l ⟶ cartesianStableFamily (F u D) r from
    D.hom (l ≫ u) (i₁ := ()) (i₂ := ()) l r rfl pullback.condition.symm)

private abbrev arrow (t : V ⟶ S) (i j : V ⟶ T) (hi : i ≫ u = t) (hj : j ≫ u = t) :
    cartesianStableFamily (F u D) i ⟶ cartesianStableFamily (F u D) j :=
  D.hom t (i₁ := ()) (i₂ := ()) i j hi hj

private def onTest (t : V ⟶ S) (i j : V ⟶ T) (hi : i ≫ u = t) (hj : j ≫ u = t)
    (x : V ⟶ X) (hx : x ≫ p = i) : V ⟶ X :=
  pullback.lift x (𝟙 V) (hx.trans (Category.id_comp _).symm) ≫
    (arrow u D t i j hi hj).iso.hom ≫ pullback.fst p j

set_option maxHeartbeats 700000 in
-- A test change uses the same total-scheme arrow after the direct-to-iterated associator.
private theorem transport_onTest (t : V ⟶ S) (i j : V ⟶ T)
    (hi : i ≫ u = t) (hj : j ≫ u = t)
    (w : V ⟶ pullback u u) (hw : w ≫ l = i) (hw' : w ≫ r = j)
    (x : V ⟶ X) (hx : x ≫ p = w ≫ l) :
    stableMarkedCechTransport u (F u D) (actualStablePseudofunctorCechArrow u D) w x hx =
      onTest u D t i j hi hj x (hx.trans hw) := by
  let e := (actualStablePseudofunctorCechArrow u D).hom
  let z := pullback.lift x (𝟙 V) ((hx.trans hw).trans (Category.id_comp _).symm)
  have hwq : w ≫ l ≫ u = t := by rw [← Category.assoc, hw, hi]
  have h₀ : pullHom (F := stableMarkedFamilyPseudofunctor g n)
      (M₁ := F u D) (M₂ := F u D) (f₁ := l) (f₂ := r) e w i j hw hw' =
        arrow u D t i j hi hj :=
    D.pullHom_hom w (l ≫ u) t hwq (i₁ := ()) (i₂ := ()) l r rfl
      pullback.condition.symm i j hw hw'
  have h₁ := stableMarkedPullHomRestriction_fst (F u D) (F u D) l r e w i j hw hw'
  dsimp only at h₁
  rw [h₀] at h₁
  have h₂ : z ≫ markedCartesianRestriction p l w i hw = pullback.lift x w hx := by
    apply pullback.hom_ext
    · rw [Category.assoc, markedCartesianRestriction_fst, pullback.lift_fst, pullback.lift_fst]
    · simp only [z, markedCartesianRestriction, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.id_comp]
  change pullback.lift x w hx ≫ e.iso.hom ≫ pullback.fst p r =
    z ≫ (arrow u D t i j hi hj).iso.hom ≫ pullback.fst p j
  rw [h₁, ← Category.assoc z, h₂]

local notation "move" =>
  stableMarkedCechTransport u (F u D) (actualStablePseudofunctorCechArrow u D)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
-- The two steps on a test scheme use the very same lift into its middle Cartesian family.
private theorem transport_triangle (w₀₁ w₁₂ w₀₂ : V ⟶ pullback u u)
    (h₁ : w₀₁ ≫ r = w₁₂ ≫ l) (h₂ : w₁₂ ≫ r = w₀₂ ≫ r)
    (h₀ : w₀₁ ≫ l = w₀₂ ≫ l) (x : V ⟶ X) (hx : x ≫ p = w₀₁ ≫ l) :
    let y := move w₀₁ x hx
    move w₁₂ y ((stableMarkedCechTransport_over u (F u D)
      (actualStablePseudofunctorCechArrow u D) w₀₁ x hx).trans h₁) =
      move w₀₂ x (hx.trans h₀) := by
  intro y
  let i := w₀₁ ≫ l
  let j := w₀₁ ≫ r
  let k := w₁₂ ≫ r
  let t := i ≫ u
  have hj : j ≫ u = t := by
    change (w₀₁ ≫ r) ≫ u = (w₀₁ ≫ l) ≫ u
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hk : k ≫ u = t := by
    change (w₁₂ ≫ r) ≫ u = t
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← h₁]
    exact hj
  have hy : y ≫ p = j :=
    stableMarkedCechTransport_over u (F u D) (actualStablePseudofunctorCechArrow u D) w₀₁ x hx
  let z := pullback.lift x (𝟙 V) (hx.trans (Category.id_comp i).symm)
  let z' := pullback.lift y (𝟙 V) (hy.trans (Category.id_comp j).symm)
  let a := arrow u D t i j rfl hj
  let b := arrow u D t j k hj hk
  let c := arrow u D t i k rfl hk
  have hxy : y = z ≫ a.iso.hom ≫ pullback.fst p j :=
    transport_onTest u D t i j rfl hj w₀₁ rfl rfl x hx
  have hz : z' = z ≫ a.iso.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      exact (pullback.lift_fst _ _ _).trans hxy
    · have ho : a.iso.hom ≫ pullback.snd p j = pullback.snd p i := a.hom_over
      rw [Category.assoc, ho]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have h₁₂ : move w₁₂ y (hy.trans h₁) = z' ≫ b.iso.hom ≫ pullback.fst p k :=
    transport_onTest u D t j k hj hk w₁₂ h₁.symm rfl y _
  have h₀₂ : move w₀₂ x (hx.trans h₀) = z ≫ c.iso.hom ≫ pullback.fst p k :=
    transport_onTest u D t i k rfl hk w₀₂ h₀.symm h₂.symm x _
  have hab : a ≫ b = c :=
    D.hom_comp t (i₁ := ()) (i₂ := ()) (i₃ := ()) i j k rfl hj hk
  have hTotal : a.iso.hom ≫ b.iso.hom = c.iso.hom :=
    congrArg (fun f : cartesianStableFamily (F u D) i ⟶
      cartesianStableFamily (F u D) k => f.iso.hom) hab
  rw [h₁₂, h₀₂, hz, Category.assoc, ← Category.assoc a.iso.hom, hTotal]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1500000 in
-- The three pairs below are the actual projections defining the original marked cocycle.
/-- Restricting a genuine descent datum to the double overlap satisfies the geometric
Čech cocycle used by the original graded projective construction. -/
theorem actualStablePseudofunctorCechArrow_cocycle :
    StableMarkedCechCocycle u (F u D) (actualStablePseudofunctorCechArrow u D) := by
  let f := pullback.fst (l ≫ u) u
  let k := pullback.snd (l ≫ u) u
  let b := pullback.lift (f ≫ r) k (by
    rw [Category.assoc, ← pullback.condition]
    exact pullback.condition)
  let c := pullback.lift (f ≫ l) k (by
    rw [Category.assoc]
    exact pullback.condition)
  let z := pullback.snd p (f ≫ l)
  let x := pullback.fst p (f ≫ l)
  have h₁ : (z ≫ f) ≫ r = (z ≫ b) ≫ l := by
    rw [Category.assoc, Category.assoc, show b ≫ l = f ≫ r from pullback.lift_fst _ _ _]
  have h₂ : (z ≫ b) ≫ r = (z ≫ c) ≫ r := by
    rw [Category.assoc, Category.assoc, show b ≫ r = k from pullback.lift_snd _ _ _,
      show c ≫ r = k from pullback.lift_snd _ _ _]
  have h₀ : (z ≫ f) ≫ l = (z ≫ c) ≫ l := by
    rw [Category.assoc, Category.assoc, show c ≫ l = f ≫ l from pullback.lift_fst _ _ _]
  have hx : x ≫ p = (z ≫ f) ≫ l := by
    rw [Category.assoc]
    exact pullback.condition
  exact transport_triangle u D (z ≫ f) (z ≫ b) (z ≫ c) h₁ h₂ h₀ x hx

end WP.AlgebraicGeometry.MarkedCurves
