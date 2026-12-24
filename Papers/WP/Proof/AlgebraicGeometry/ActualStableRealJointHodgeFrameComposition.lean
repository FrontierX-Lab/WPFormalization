import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeFramePoint

/-! The Hodge point of the composite represents the composite of the two Hodge points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "R₀" => Joint.comparisons st
local notation "Idx" => Index (families st)


namespace Frame

variable {i j k : Idx} {x y z : Model d} (A : Frame i x) (B : Frame j y) (C : Frame k z)
    (f : (P).curve i x ⟶ (P).curve j y) (g : (P).curve j y ⟶ (P).curve k z)

theorem compatible : A.point B f ≫ Chart.target A.center B.center =
    B.point C g ≫ Chart.source B.center C.center :=
  (A.right B f).trans (B.left C g).symm

theorem same : (A.framed B f).toRight = f.iso.hom ≫ (B.framed C g).toLeft := by
  apply pullback.hom_ext
  · unfold framed
    rw [MarkedChartSpan.liftRight_fst]
    change _ = f.iso.hom ≫ pullback.lift _ _ _ ≫ _
    rw [pullback.lift_fst]
    rfl
  · unfold framed
    rw [MarkedChartSpan.liftRight_snd]
    change _ = f.iso.hom ≫ pullback.lift _ _ _ ≫ _
    rw [pullback.lift_snd,← Category.assoc]
    exact congrArg (· ≫ B.v) f.hom_over.symm

theorem far : (A.framed C (f ≫ g)).toRight = f.iso.hom ≫ (B.framed C g).toRight := by
  apply pullback.hom_ext
  · unfold framed
    rw [MarkedChartSpan.liftRight_fst,Category.assoc,MarkedChartSpan.liftRight_fst]
    change ((f.iso.hom ≫ g.iso.hom) ≫ _) ≫ _ = f.iso.hom ≫ (g.iso.hom ≫ _) ≫ _
    simp only [Category.assoc]
  · unfold framed
    rw [MarkedChartSpan.liftRight_snd,Category.assoc,MarkedChartSpan.liftRight_snd,
      ← Category.assoc]
    exact congrArg (· ≫ C.v) f.hom_over.symm

abbrev pair := pullback.lift _ _ (A.compatible B C f g)

local notation "D" => Chart.original (Sigma.fst i) (Sigma.fst j) (Frame.center A) (Frame.center B)
local notation "E" => Chart.original (Sigma.fst j) (Sigma.fst k) (Frame.center B) (Frame.center C)
local notation "J" => Chart.original (Sigma.fst i) (Sigma.fst k) (Frame.center A) (Frame.center C)
local notation "U" => Composable.front (D) (E)
local notation "W" => Composable.back (D) (E)
local notation "T" => Composable.outer (D) (E)
local notation "p" => pair A B C f g

theorem outer : (A.framed C (f ≫ g)).Factors (T) p := by
  obtain ⟨hl,_,u,hu,hu₁,hu₂⟩ := A.point_spec B f
  obtain ⟨_,hr,v,hv,hv₁,hv₂⟩ := B.point_spec C g
  let L := (D).span.projection
  let M := (E).span.projection
  let a := Composable.first (D) (E)
  let b := Composable.second (D) (E)
  have hp : p ≫ a = A.point B f := pullback.lift_fst _ _ _
  have hq : p ≫ b = B.point C g := pullback.lift_snd _ _ _
  let u' : (A.framed B f).curve ⟶ (U).curve :=
    pullback.lift u ((A.framed B f).projection ≫ p)
      (show u ≫ L = ((A.framed B f).projection ≫ p) ≫ a by rw [Category.assoc,hp]; exact hu)
  let v' : (A.framed B f).curve ⟶ (W).curve :=
    pullback.lift (f.iso.hom ≫ v) ((A.framed B f).projection ≫ p)
      (show (f.iso.hom ≫ v) ≫ M = ((A.framed B f).projection ≫ p) ≫ b by
        rw [Category.assoc,Category.assoc (A.framed B f).projection,hq]
        change f.iso.hom ≫ v ≫ (E).span.projection = _
        rw [hv,← Category.assoc]
        exact congrArg (· ≫ B.point C g) f.hom_over)
  have h₁ : u' ≫ pullback.fst L a = u := pullback.lift_fst _ _ _
  have h₂ : u' ≫ (U).projection = (A.framed B f).projection ≫ p := pullback.lift_snd _ _ _
  have h₃ : v' ≫ pullback.fst M b = f.iso.hom ≫ v := pullback.lift_fst _ _ _
  have h₄ : v' ≫ (W).projection = (A.framed B f).projection ≫ p := pullback.lift_snd _ _ _
  have h : u' ≫ Composable.identify (D) (E) = v' := by
    apply (W).leftCart.hom_ext
    · rw [Category.assoc,Composable.identify_left]
      change u' ≫ pullback.fst L a ≫ (D).span.toRight =
        v' ≫ pullback.fst M b ≫ (E).span.toLeft
      rw [← Category.assoc,h₁,hu₂,← Category.assoc,h₃,Category.assoc,hv₁]
      exact A.same B C f g
    · rw [Category.assoc,Composable.identify_projection,h₂,h₄]
  refine ⟨?_,?_,u',h₂,?_,?_⟩
  · change p ≫ a ≫ (D).span.left = _
    rw [← Category.assoc,hp,hl]
    rfl
  · change p ≫ b ≫ (E).span.right = _
    rw [← Category.assoc,hq,hr]
    rfl
  · change u' ≫ pullback.fst L a ≫ (D).span.toLeft = _
    rw [← Category.assoc,h₁,hu₁]
    rfl
  · change u' ≫ Composable.identify (D) (E) ≫ pullback.fst M b ≫ (E).span.toRight = _
    rw [← Category.assoc,h,← Category.assoc,h₃,Category.assoc,hv₂]
    exact (A.far B C f g).symm

theorem point_comp :
    A.pair B C f g ≫ Chart.composition A.center B.center C.center = A.point C (f ≫ g) :=
  A.point_unique C (f ≫ g) ((A.outer B C f g).trans (Composable.compose_factors (D) (E) (J)))

end Frame
end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
